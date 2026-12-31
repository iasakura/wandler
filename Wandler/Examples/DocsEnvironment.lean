/-
The document app when requests are not all that changes its state. Two examples of such changes:

* `AdministratorRevokes`: an administrator takes permissions away. It meets all that the theorems
  assume, so all of them hold. The change works, too: `no_read_after_permission_taken`.
* `ForgetsLogouts`: something removes the tokens of those who have logged out, to save space. It
  makes no token valid, and yet a logout does not work any more: `forgetting_undoes_logout`.
-/
module

public import Wandler.Examples.DocsHistory

@[expose] public section

noncomputable section

namespace Wandler.Docs

open Perennial

/-! ## An administrator who takes permissions away -/

/-- The administrator takes the permission to read a document away from a user. -/
inductive AdministratorRevokes : Environment
  | takes {state : DocState} {doc : DocName} {user : UserName} :
      AdministratorRevokes state
        { state with readers :=
            state.readers.insert doc ((state.readersOf doc).filter (· ≠ user)) }

theorem administrator_issuesNoToken : IssuesNoToken AdministratorRevokes :=
  fun _ _ _ _ change valid => by cases change; exact valid

theorem administrator_keepsLogouts : KeepsLogouts AdministratorRevokes :=
  fun _ _ _ change revoked => by cases change; exact revoked

theorem administrator_keepsContents : KeepsContents AdministratorRevokes :=
  fun _ _ _ change => by cases change; rfl

theorem administrator_givesNoPermission : GivesNoPermission AdministratorRevokes :=
  fun _ _ doc user change reader => by
    cases change
    rw [DocState.readersOf_insert] at reader
    split at reader
    · next same => subst same; exact (List.mem_filter.1 reader).1
    · exact reader

/-- A user who cannot read a document gets no permission but from a request that shares it with
them. -/
theorem DocStep.gives_permission {settings : DocSettings} {before after : DocState}
    {action : DocAction} {result : DocResult} {doc : DocName} {user : UserName}
    (step : DocStep settings before action result after)
    (reader : user ∈ after.readersOf doc) :
    user ∈ before.readersOf doc ∨
      ∃ token : Token, action = .share token doc user ∧ result = .done := by
  cases step with
  | share _ =>
    rw [DocState.readersOf_insert] at reader
    split at reader
    · next same =>
      subst same
      rcases List.mem_cons.1 reader with rfl | reader
      · exact .inr ⟨_, rfl, rfl⟩
      · exact .inl reader
    · exact .inl reader
  | unshare _ =>
    rw [DocState.readersOf_insert] at reader
    split at reader
    · next same => subst same; exact .inl ((List.mem_filter.1 reader).1)
    · exact .inl reader
  | _ => exact .inl reader

/-- When a change without a request has taken the permission to read `doc` from `user`, they do not
have it, until a request shares the document with them again. -/
theorem permission_stays_taken {environment : Environment}
    (gives : GivesNoPermission environment)
    {settings : DocSettings} {procedureOf : Request → Procedure DocAction DocResult}
    {beforeChange between : List (TraceItem (docApp settings procedureOf environment))}
    {doc : DocName} {user : UserName} {stateBefore stateAfter finalState : DocState}
    {pending : (docApp settings procedureOf environment).Pending}
    (run : (docApp settings procedureOf environment).Run
      (beforeChange ++ .environment stateBefore stateAfter :: between) finalState pending)
    (taken : user ∉ stateAfter.readersOf doc)
    (notShared : ∀ (shareId : ReqId) (sharerToken : Token) (stateAtShare : DocState),
      .action shareId (.share sharerToken doc user) .done stateAtShare ∉ between) :
    user ∉ finalState.readersOf doc := by
  induction between using snocInduction generalizing finalState pending with
  | nil =>
    obtain ⟨_, _, _, _, rfl, _⟩ := run.snoc
    exact taken
  | snoc between item ih =>
    rw [← List.cons_append, ← List.append_assoc] at run
    obtain ⟨_, _, run, moves⟩ := run.snoc
    have notReader := ih run fun shareId sharerToken stateAtShare shared =>
      notShared shareId sharerToken stateAtShare (List.mem_append_left _ shared)
    cases item with
    | http _ => cases moves; exact notReader
    | action _ _ _ _ =>
      obtain ⟨rfl, step⟩ := moves
      intro reader
      rcases DocStep.gives_permission step reader with reader | ⟨_, rfl, rfl⟩
      · exact notReader reader
      · exact notShared _ _ _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
    | environment _ _ =>
      obtain ⟨rfl, rfl, change⟩ := moves
      exact fun reader => notReader (gives _ _ _ _ change reader)

/-- Until then, a read with a token of `user` is denied. -/
theorem no_read_after_permission_taken {environment : Environment}
    (gives : GivesNoPermission environment)
    {settings : DocSettings} {procedureOf : Request → Procedure DocAction DocResult}
    {beforeChange between later : List (TraceItem (docApp settings procedureOf environment))}
    {finalState : DocState} {pending : (docApp settings procedureOf environment).Pending}
    {readId : ReqId} {token : Token} {doc : DocName} {user : UserName} {result : DocResult}
    {stateBefore stateAfter stateAtRead : DocState}
    (run : (docApp settings procedureOf environment).Run
      (beforeChange ++ .environment stateBefore stateAfter :: between ++
        .action readId (.read token doc) result stateAtRead :: later)
      finalState pending)
    (taken : user ∉ stateAfter.readersOf doc)
    (notShared : ∀ (shareId : ReqId) (sharerToken : Token) (stateAtShare : DocState),
      .action shareId (.share sharerToken doc user) .done stateAtShare ∉ between)
    (ofUser : stateAtRead.tokenStatus token = .valid user) :
    result = .denied := by
  obtain ⟨_, _, _, run, _, step⟩ := run.at_action
  have notReader := permission_stays_taken gives run taken notShared
  cases step with
  | read may =>
    obtain ⟨user', valid, reader⟩ := may
    cases ofUser.symm.trans valid
    exact absurd reader notReader
  | denied => rfl

/-! ## Forgetting who has logged out -/

/-- A token whose user logged out is removed. It is then like one that was never issued. -/
inductive ForgetsLogouts : Environment
  | forgets {state : DocState} {token : Token} :
      state.tokenStatus token = .revoked →
      ForgetsLogouts state { state with tokens := state.tokens.delete token }

theorem DocState.tokenStatus_delete (state : DocState) (token token' : Token) :
    ({ state with tokens := state.tokens.delete token } : DocState).tokenStatus token' =
      if token = token' then .unused else state.tokenStatus token' := by
  unfold DocState.tokenStatus
  rw [GMap.lookup_delete_iff]
  split <;> rfl

theorem forgetting_issuesNoToken : IssuesNoToken ForgetsLogouts :=
  fun _ _ _ _ change valid => by
    cases change
    rw [DocState.tokenStatus_delete] at valid
    split at valid
    · cases valid
    · exact valid

section run
variable (settings : DocSettings) (procedureOf : Request → Procedure DocAction DocResult)
  (token : Token) (user : UserName) (password : Password) (doc : DocName)
  (logoutRequest loginRequest readRequest : Request) (logoutId loginId readId : ReqId)

/-- What the server knows after the logout. -/
def afterLogout : DocState :=
  { settings.initial with tokens := settings.initial.tokens.insert token .revoked }

/-- And after it has forgotten the logout. -/
def afterForgetting : DocState :=
  { afterLogout settings token with tokens := (afterLogout settings token).tokens.delete token }

/-- `login` issues `token` again. -/
def afterLogin : DocState :=
  { afterForgetting settings token with
    tokens := (afterForgetting settings token).tokens.insert token (.valid user) }

/-- After the response to the logout, the server forgets the token, somebody logs in and gets the
same one, and a request that arrives after all this reads the document with it. -/
def forgettingTrace : List (TraceItem (docApp settings procedureOf ForgetsLogouts)) :=
  [ .http (.req logoutId logoutRequest),
    .action logoutId (.logout token) .done settings.initial,
    .http (.resp logoutId { status := 200, body := ascii "Logged out\n" }),
    .environment (afterLogout settings token) (afterForgetting settings token),
    .http (.req loginId loginRequest),
    .action loginId (.login user password) (.issued token) (afterForgetting settings token),
    .http (.resp loginId (loggedIn token)),
    .http (.req readId readRequest),
    .action readId (.read token doc) (.content (settings.initial.content doc))
      (afterLogin settings token user),
    .http (.resp readId { status := 200, body := settings.initial.content doc }) ]

/-- This is a run, so `KeepsLogouts` in `no_read_after_logout_environment` cannot be replaced by
`IssuesNoToken`. The new token is one that the server chooses, and the model lets it choose any that
it does not know. -/
theorem forgetting_undoes_logout {someone : UserName}
    (isValid : settings.initial.tokenStatus token = .valid someone)
    (right : settings.passwordOf user = some password)
    (isReader : user ∈ settings.initial.readersOf doc)
    (logsOut : procedureOf logoutRequest = logoutProcedure token)
    (logsIn : procedureOf loginRequest = loginProcedure user password)
    (reads : procedureOf readRequest = readProcedure token doc) :
    ∃ (state : DocState) (pending : (docApp settings procedureOf ForgetsLogouts).Pending),
      (docApp settings procedureOf ForgetsLogouts).Run
        (forgettingTrace settings procedureOf token user password doc
          logoutRequest loginRequest readRequest logoutId loginId readId) state pending := by
  have logsOut : (docApp settings procedureOf ForgetsLogouts).procedure logoutRequest = _ := logsOut
  have logsIn : (docApp settings procedureOf ForgetsLogouts).procedure loginRequest = _ := logsIn
  have reads : (docApp settings procedureOf ForgetsLogouts).procedure readRequest = _ := reads
  have r0 := App.Run.start (A := docApp settings procedureOf ForgetsLogouts)
  have r1 := App.Run.requestArrives logoutId logoutRequest r0
  rw [logsOut] at r1
  have r2 := r1.actionHappens (requestId := logoutId)
    (by simp only [App.Pending.set, reduceIte]; rfl) (DocStep.logout isValid)
  have r3 := r2.responseLeaves (requestId := logoutId)
    (by simp only [App.Pending.set, reduceIte]; rfl)
  have r4 := r3.environmentActs (stateAfter := afterForgetting settings token)
    (ForgetsLogouts.forgets (by rw [DocState.tokenStatus_insert, ite_eq_left rfl]))
  have r5 := App.Run.requestArrives loginId loginRequest r4
  rw [logsIn] at r5
  have r6 := r5.actionHappens (requestId := loginId) (stateAfter := afterLogin settings token user)
    (by simp only [App.Pending.set, reduceIte]; rfl)
    (DocStep.login right (by rw [afterForgetting, DocState.tokenStatus_delete, ite_eq_left rfl]))
  have r7 := r6.responseLeaves (requestId := loginId)
    (by simp only [App.Pending.set, reduceIte]; rfl)
  have r8 := App.Run.requestArrives readId readRequest r7
  rw [reads] at r8
  have r9 := r8.actionHappens (requestId := readId)
    (by simp only [App.Pending.set, reduceIte]; rfl)
    (DocStep.read
      ⟨user, by rw [afterLogin, DocState.tokenStatus_insert, ite_eq_left rfl], isReader⟩)
  exact ⟨_, _, r9.responseLeaves (requestId := readId)
    (by simp only [App.Pending.set, reduceIte]; rfl)⟩

end run

end Wandler.Docs
