/-
The document application over a database with snapshot isolation.

The model of `Wandler/Examples/Docs.lean` stays as it is, and its theorems with it. This file says
what the handlers would do with a database (`Wandler/App/Snapshot.lean`) that holds the tokens, the
readers and the contents, and proves that every HTTP history of that server is one of the model:

* `stateOf`: the state of the model that a store stands for.
* `readTransaction`, `loginTransaction`, …: one transaction for each action of the model.
  `carryOut` runs it, and `snapshotDocs` is the server: each request does what `docProcedure` says,
  with each action carried out by its transaction, which is tried again when the database refuses.
* `snapshotDocs_produces`: every HTTP history of `snapshotDocs` is one of `docApp`.
* `snapshot_document_needs_login`, `snapshot_no_get_after_logout`: so the theorems about
  authentication, authorization and revocation hold for it.

What had to be proved for the application: that each transaction, as one action, is its action of
the model (`Transaction.Does`), and that it writes what it reads. Neither looks at two transactions
at once.

Reading a document writes nothing, so it may read any key. The other transactions have to write
every key that they read. `share` and `unshare` read the token and change only the readers, so they
write the token back as it was. Without that, they are not single actions:
`unshareWithoutToken_reads_more`, and the history after it.

The code and its proof in Iris are not here.
-/
module

public import Wandler.App.Snapshot
public import Wandler.Examples.DocsHistory

@[expose] public section

noncomputable section

namespace Wandler.Docs

open Perennial

/-! ## What the database holds -/

inductive DocKey where
  | token (token : Token)
  | readers (doc : DocName)
  | content (doc : DocName)
deriving DecidableEq

inductive DocValue where
  | token (status : TokenStatus)
  | readers (users : List UserName)
  | content (bytes : Bytes)

def DocKey.token? : DocKey → Option Token
  | .token name => some name
  | _ => none

def DocKey.readers? : DocKey → Option DocName
  | .readers doc => some doc
  | _ => none

def DocKey.content? : DocKey → Option DocName
  | .content doc => some doc
  | _ => none

def DocValue.token? : DocValue → Option TokenStatus
  | .token status => some status
  | _ => none

def DocValue.readers? : DocValue → Option (List UserName)
  | .readers users => some users
  | _ => none

def DocValue.content? : DocValue → Option Bytes
  | .content bytes => some bytes
  | _ => none

/-- The entries of `store` under the keys `keyOf name`, where `entryOf` can read the value. -/
def table {Name Entry : Type} (store : GMap DocKey DocValue) (keyOf : Name → DocKey)
    (nameOf : DocKey → Option Name) (inverse : ∀ name : Name, nameOf (keyOf name) = some name)
    (entryOf : DocValue → Option Entry) : GMap Name Entry where
  lookup name := (store !! keyOf name).bind entryOf
  finite := by
    obtain ⟨keys, complete⟩ := store.finite
    refine ⟨keys.filterMap nameOf, fun name isSome =>
      List.mem_filterMap.2 ⟨keyOf name, complete _ ?_, inverse name⟩⟩
    change ((store !! keyOf name).bind entryOf).isSome = true at isSome
    cases looked : store !! keyOf name with
    | none => rw [looked] at isSome; cases isSome
    | some _ => rfl

/-- The state of the model that a store stands for. -/
def stateOf (store : GMap DocKey DocValue) : DocState where
  tokens := table store .token DocKey.token? (fun _ => rfl) DocValue.token?
  readers := table store .readers DocKey.readers? (fun _ => rfl) DocValue.readers?
  contents := table store .content DocKey.content? (fun _ => rfl) DocValue.content?

/-! ## The transactions -/

/-- The user of `token`, if the token is valid and the user may read `doc`. -/
def readerOf (state : DocState) (token : Token) (doc : DocName) : Option UserName :=
  match state.tokenStatus token with
  | .valid user => if user ∈ state.readersOf doc then some user else none
  | _ => none

def readTransaction (token : Token) (doc : DocName) : Transaction DocKey DocValue DocResult :=
  fun snapshot =>
    match readerOf (stateOf snapshot) token doc with
    | some _ => .done (.content ((stateOf snapshot).content doc))
    | none => .done .denied

def loginTransaction (settings : DocSettings) (user : UserName) (password : Password)
    (newToken : Token) : Transaction DocKey DocValue DocResult :=
  fun snapshot =>
    if settings.passwordOf user = some password then
      match (stateOf snapshot).tokenStatus newToken with
      | .unused => .write {[DocKey.token newToken := DocValue.token (.valid user)]} (.issued newToken)
      | _ => .done .denied
    else .done .denied

def logoutTransaction (token : Token) : Transaction DocKey DocValue DocResult :=
  fun snapshot =>
    match (stateOf snapshot).tokenStatus token with
    | .valid _ => .write {[DocKey.token token := DocValue.token .revoked]} .done
    | _ => .done .denied

/-- It reads the token and does not change it, so it writes the token back as it was. -/
def shareTransaction (token : Token) (doc : DocName) (user : UserName) :
    Transaction DocKey DocValue DocResult :=
  fun snapshot =>
    match readerOf (stateOf snapshot) token doc with
    | some owner =>
      .write
        (<[DocKey.token token := DocValue.token (.valid owner)]>
          {[DocKey.readers doc := DocValue.readers (user :: (stateOf snapshot).readersOf doc)]})
        .done
    | none => .done .denied

/-- It writes the token back, as `shareTransaction` does. -/
def unshareTransaction (token : Token) (doc : DocName) (user : UserName) :
    Transaction DocKey DocValue DocResult :=
  fun snapshot =>
    match readerOf (stateOf snapshot) token doc with
    | some owner =>
      .write
        (<[DocKey.token token := DocValue.token (.valid owner)]>
          {[DocKey.readers doc :=
            DocValue.readers (((stateOf snapshot).readersOf doc).filter (· ≠ user))]})
        .done
    | none => .done .denied

/-! ## The server -/

/-- How an action of the model is carried out: by its transaction. A login first chooses a token.
An action whose transaction did not happen is `denied`, which the model allows for every action. -/
def carryOut (settings : DocSettings) (action : DocAction)
    (next : DocResult →
      Procedure (Atomic.Action DocKey DocValue DocResult) (Atomic.Result DocResult Token)) :
    Procedure (Atomic.Action DocKey DocValue DocResult) (Atomic.Result DocResult Token) :=
  match action with
  | .login user password =>
    .perform .choose fun
      | .chosen newToken =>
        Atomic.run (loginTransaction settings user password newToken) .denied next
      | _ => next .denied
  | .logout token => Atomic.run (logoutTransaction token) .denied next
  | .read token doc => Atomic.run (readTransaction token doc) .denied next
  | .share token doc user => Atomic.run (shareTransaction token doc user) .denied next
  | .unshare token doc user => Atomic.run (unshareTransaction token doc user) .denied next

/-- What a request does: what `docProcedure` says, with a transaction for each action. -/
def transactions (settings : DocSettings) (request : Request) :
    Procedure (Atomic.Action DocKey DocValue DocResult) (Atomic.Result DocResult Token) :=
  (docProcedure request).carryOut (carryOut settings)

/-- The server over a database with snapshot isolation that holds `store` at the start. It tries a
transaction up to `retries + 1` times. -/
abbrev snapshotDocs (settings : DocSettings) (store : GMap DocKey DocValue) (retries : Nat) : App :=
  Snapshot.app store fun request => Snapshot.lower retries (transactions settings request)

/-! ## What a store stands for -/

section stateOf
variable (store : GMap DocKey DocValue)

theorem tokenStatus_stateOf (token : Token) :
    (stateOf store).tokenStatus token =
      ((store !! DocKey.token token).bind DocValue.token?).getD .unused := rfl

theorem readersOf_stateOf (doc : DocName) :
    (stateOf store).readersOf doc =
      ((store !! DocKey.readers doc).bind DocValue.readers?).getD [] := rfl

theorem content_stateOf (doc : DocName) :
    (stateOf store).content doc =
      ((store !! DocKey.content doc).bind DocValue.content?).getD [] := rfl

theorem stateOf_insert_token (token : Token) (status : TokenStatus) :
    stateOf (<[DocKey.token token := DocValue.token status]> store) =
      { stateOf store with tokens := (stateOf store).tokens.insert token status } := by
  unfold stateOf
  congr 1
  apply GMap.ext
  intro name
  simp only [table, GMap.lookup_mk, GMap.lookup_insert_eq_iff, DocKey.token.injEq]
  split <;> rfl

theorem stateOf_insert_readers (doc : DocName) (users : List UserName) :
    stateOf (<[DocKey.readers doc := DocValue.readers users]> store) =
      { stateOf store with readers := (stateOf store).readers.insert doc users } := by
  unfold stateOf
  congr 1
  apply GMap.ext
  intro name
  simp only [table, GMap.lookup_mk, GMap.lookup_insert_eq_iff, DocKey.readers.injEq]
  split <;> rfl

/-- Writing a valid token back does not change the state. -/
theorem stateOf_insert_same_token {token : Token} {user : UserName}
    (valid : (stateOf store).tokenStatus token = .valid user) :
    stateOf (<[DocKey.token token := DocValue.token (.valid user)]> store) = stateOf store := by
  rw [stateOf_insert_token]
  have looked : (stateOf store).tokens !! token = some (.valid user) := by
    unfold DocState.tokenStatus at valid
    cases looked : (stateOf store).tokens.lookup token with
    | none => rw [looked] at valid; cases valid
    | some status => rw [looked] at valid; exact congrArg some valid
  rw [GMap.insert_id _ _ _ looked]

end stateOf

theorem readerOf_some {state : DocState} {token : Token} {doc : DocName} {user : UserName}
    (found : readerOf state token doc = some user) :
    state.tokenStatus token = .valid user ∧ user ∈ state.readersOf doc := by
  unfold readerOf at found
  split at found
  · next owner valid =>
    split at found
    · cases found; exact ⟨valid, ‹_›⟩
    · cases found
  · cases found

/-! ## Each transaction is its action of the model -/

section does
variable (settings : DocSettings) (procedureOf : Request → Procedure DocAction DocResult)

theorem readTransaction_does (token : Token) (doc : DocName) :
    (readTransaction token doc).Does (docApp settings procedureOf) stateOf (.read token doc) where
  done store outcome decided := by
    unfold readTransaction at decided
    split at decided <;> cases decided
    · next user found =>
      obtain ⟨valid, reader⟩ := readerOf_some found
      exact .read ⟨user, valid, reader⟩
    · exact .denied
  write store writes outcome decided := by
    unfold readTransaction at decided
    split at decided <;> cases decided

theorem loginTransaction_does (user : UserName) (password : Password) (newToken : Token) :
    (loginTransaction settings user password newToken).Does (docApp settings procedureOf) stateOf
      (.login user password) where
  done store outcome decided := by
    unfold loginTransaction at decided
    repeat' split at decided
    all_goals cases decided
    all_goals exact .denied
  write store writes outcome decided := by
    unfold loginTransaction at decided
    repeat' split at decided
    all_goals cases decided
    next right _ unused =>
      rw [← GMap.insert_union_singleton_l, stateOf_insert_token]
      exact .login right unused

theorem logoutTransaction_does (token : Token) :
    (logoutTransaction token).Does (docApp settings procedureOf) stateOf (.logout token) where
  done store outcome decided := by
    unfold logoutTransaction at decided
    split at decided <;> cases decided
    exact .denied
  write store writes outcome decided := by
    unfold logoutTransaction at decided
    split at decided <;> cases decided
    next user valid =>
      rw [← GMap.insert_union_singleton_l, stateOf_insert_token]
      exact .logout valid

theorem shareTransaction_does (token : Token) (doc : DocName) (user : UserName) :
    (shareTransaction token doc user).Does (docApp settings procedureOf) stateOf
      (.share token doc user) where
  done store outcome decided := by
    unfold shareTransaction at decided
    split at decided <;> cases decided
    exact .denied
  write store writes outcome decided := by
    unfold shareTransaction at decided
    split at decided <;> cases decided
    next owner found =>
      obtain ⟨valid, reader⟩ := readerOf_some found
      rw [← GMap.insert_union_l, ← GMap.insert_union_singleton_l,
        stateOf_insert_same_token _ (by rw [stateOf_insert_readers]; exact valid),
        stateOf_insert_readers]
      exact .share ⟨owner, valid, reader⟩

theorem unshareTransaction_does (token : Token) (doc : DocName) (user : UserName) :
    (unshareTransaction token doc user).Does (docApp settings procedureOf) stateOf
      (.unshare token doc user) where
  done store outcome decided := by
    unfold unshareTransaction at decided
    split at decided <;> cases decided
    exact .denied
  write store writes outcome decided := by
    unfold unshareTransaction at decided
    split at decided <;> cases decided
    next owner found =>
      obtain ⟨valid, reader⟩ := readerOf_some found
      rw [← GMap.insert_union_l, ← GMap.insert_union_singleton_l,
        stateOf_insert_same_token _ (by rw [stateOf_insert_readers]; exact valid),
        stateOf_insert_readers]
      exact .unshare ⟨owner, valid, reader⟩

/-- `carryOut` carries out every action of the model. -/
theorem carryOut_does (store : GMap DocKey DocValue)
    (lowerProcedure : Request →
      Procedure (Atomic.Action DocKey DocValue DocResult) (Atomic.Result DocResult Token))
    (action : DocAction)
    (next : DocResult →
      Procedure (Atomic.Action DocKey DocValue DocResult) (Atomic.Result DocResult Token))
    (upperNext : DocResult → Procedure DocAction DocResult)
    (rest : ∀ result : DocResult,
      Implements (Atomic.app store lowerProcedure) (docApp settings procedureOf) stateOf
        (next result) (upperNext result)) :
    Implements (Atomic.app store lowerProcedure) (docApp settings procedureOf) stateOf
      (carryOut settings action next) (.perform action upperNext) := by
  have mayFail (action : DocAction) (state : DocState) :
      (docApp settings procedureOf).step state action .denied state := .denied
  cases action with
  | login user password =>
    rw [carryOut]
    refine Atomic.choose_implements (Key := DocKey) (upper := docApp settings procedureOf) fun newToken => ?_
    exact Atomic.run_implements (loginTransaction_does settings procedureOf user password newToken)
      (mayFail _) rest
  | logout token =>
    exact Atomic.run_implements (logoutTransaction_does settings procedureOf token) (mayFail _) rest
  | read token doc =>
    exact Atomic.run_implements (readTransaction_does settings procedureOf token doc) (mayFail _)
      rest
  | share token doc user =>
    exact Atomic.run_implements (shareTransaction_does settings procedureOf token doc user)
      (mayFail _) rest
  | unshare token doc user =>
    exact Atomic.run_implements (unshareTransaction_does settings procedureOf token doc user)
      (mayFail _) rest

end does

/-! ## Each transaction writes what it reads -/

theorem readerOf_same {snapshot current : GMap DocKey DocValue} {token : Token} {doc : DocName}
    (same : ∀ key ∈ [DocKey.token token, DocKey.readers doc], current !! key = snapshot !! key) :
    readerOf (stateOf current) token doc = readerOf (stateOf snapshot) token doc ∧
      (stateOf current).readersOf doc = (stateOf snapshot).readersOf doc := by
  have sameReaders : (stateOf current).readersOf doc = (stateOf snapshot).readersOf doc := by
    rw [readersOf_stateOf, readersOf_stateOf, same _ (by simp)]
  refine ⟨?_, sameReaders⟩
  unfold readerOf
  rw [tokenStatus_stateOf, tokenStatus_stateOf, same _ (by simp), sameReaders]

theorem readTransaction_writesWhatItReads (token : Token) (doc : DocName) :
    (readTransaction token doc).WritesWhatItReads := by
  intro snapshot current writes outcome decided
  unfold readTransaction at decided
  split at decided <;> cases decided

theorem loginTransaction_writesWhatItReads (settings : DocSettings) (user : UserName)
    (password : Password) (newToken : Token) :
    (loginTransaction settings user password newToken).WritesWhatItReads :=
  Transaction.writesWhatItReads_of_keys [.token newToken]
    (fun snapshot current same => by
      unfold loginTransaction
      rw [tokenStatus_stateOf, tokenStatus_stateOf, same _ (by simp)])
    (fun snapshot writes outcome decided key isRead => by
      unfold loginTransaction at decided
      repeat' split at decided
      all_goals cases decided
      simp only [List.mem_singleton] at isRead
      simp [GMap.mem_iff, isRead])

theorem logoutTransaction_writesWhatItReads (token : Token) :
    (logoutTransaction token).WritesWhatItReads :=
  Transaction.writesWhatItReads_of_keys [.token token]
    (fun snapshot current same => by
      unfold logoutTransaction
      rw [tokenStatus_stateOf, tokenStatus_stateOf, same _ (by simp)])
    (fun snapshot writes outcome decided key isRead => by
      unfold logoutTransaction at decided
      split at decided <;> cases decided
      simp only [List.mem_singleton] at isRead
      simp [GMap.mem_iff, isRead])

theorem shareTransaction_writesWhatItReads (token : Token) (doc : DocName) (user : UserName) :
    (shareTransaction token doc user).WritesWhatItReads :=
  Transaction.writesWhatItReads_of_keys [.token token, .readers doc]
    (fun snapshot current same => by
      unfold shareTransaction
      rw [(readerOf_same same).1, (readerOf_same same).2])
    (fun snapshot writes outcome decided key isRead => by
      unfold shareTransaction at decided
      split at decided <;> cases decided
      simp only [List.mem_cons, List.not_mem_nil, or_false] at isRead
      rcases isRead with rfl | rfl <;> simp [GMap.mem_iff])

theorem unshareTransaction_writesWhatItReads (token : Token) (doc : DocName) (user : UserName) :
    (unshareTransaction token doc user).WritesWhatItReads :=
  Transaction.writesWhatItReads_of_keys [.token token, .readers doc]
    (fun snapshot current same => by
      unfold unshareTransaction
      rw [(readerOf_same same).1, (readerOf_same same).2])
    (fun snapshot writes outcome decided key isRead => by
      unfold unshareTransaction at decided
      split at decided <;> cases decided
      simp only [List.mem_cons, List.not_mem_nil, or_false] at isRead
      rcases isRead with rfl | rfl <;> simp [GMap.mem_iff])

/-- Every transaction of the server writes what it reads. -/
theorem transactions_writeWhatTheyRead (settings : DocSettings) (request : Request) :
    (transactions settings request).AllActions Atomic.Action.WritesWhatItReads := by
  refine carryOut_allActions (fun action next rest => ?_) (docProcedure request)
  cases action with
  | login user password =>
    exact ⟨trivial, fun result => by
      cases result with
      | chosen newToken =>
        exact Atomic.run_allActions
          (loginTransaction_writesWhatItReads settings user password newToken) rest
      | _ => exact rest _⟩
  | logout token => exact Atomic.run_allActions (logoutTransaction_writesWhatItReads token) rest
  | read token doc => exact Atomic.run_allActions (readTransaction_writesWhatItReads token doc) rest
  | share token doc user =>
    exact Atomic.run_allActions (shareTransaction_writesWhatItReads token doc user) rest
  | unshare token doc user =>
    exact Atomic.run_allActions (unshareTransaction_writesWhatItReads token doc user) rest

/-! ## The theorems -/

section theorems
variable {settings : DocSettings} {store : GMap DocKey DocValue} {retries : Nat}

/-- Every HTTP history of the server over a database with snapshot isolation is one of the model,
if the database starts with what the model starts with. -/
theorem snapshotDocs_produces (initial : stateOf store = settings.initial) {history : List Event}
    (produced : (snapshotDocs settings store retries).Produces history) :
    (docApp settings docProcedure).Produces history :=
  produces_of_implements (lower := Atomic.app store (transactions settings)) stateOf initial
    (fun request =>
      show Implements (Atomic.app store (transactions settings)) (docApp settings docProcedure)
          stateOf ((docProcedure request).carryOut (carryOut settings)) (docProcedure request) from
        carryOut_implements (lower := Atomic.app store (transactions settings))
          (upper := docApp settings docProcedure) (how := carryOut settings)
          (carryOut_does settings docProcedure store (transactions settings))
          (docProcedure request))
    (Snapshot.produces_atomic store retries (transactions settings)
      (transactions_writeWhatTheyRead settings) produced)

/-- Authentication and authorization, for the server over the database: before the content of a
document leaves, one who could read it from the start logs in with the right password. -/
theorem snapshot_document_needs_login (initial : stateOf store = settings.initial)
    (login : settings.loginOf = loginOf) (token : settings.tokenOf = tokenOf)
    (noTokens : ∀ token user, settings.initial.tokenStatus token ≠ .valid user)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (produced : (snapshotDocs settings store retries).Produces
      (before ++ .resp requestId response :: after))
    (notFixed : response.body ∉ fixedBodies) (notRefused : response ≠ .badRequest) :
    ∃ doc, response.body = settings.initial.content doc ∧
      ∃ (loginId : ReqId) (loginRequest : Request) (user : UserName) (password : Password),
        user ∈ settings.initial.readersOf doc ∧ settings.passwordOf user = some password ∧
        .req loginId loginRequest ∈ before ∧ loginOf loginRequest = some (user, password) :=
  document_needs_login login token noTokens (snapshotDocs_produces initial produced) notFixed
    notRefused

/-- Revocation, for the server over the database: once the response to a logout has left, a GET
request that arrives later with the same token does not succeed. -/
theorem snapshot_no_get_after_logout (initial : stateOf store = settings.initial)
    {beforeResponse between afterArrival later : List Event}
    {logoutId getId : ReqId} {logout get : Request} {loggedOut response : Response}
    (produced : (snapshotDocs settings store retries).Produces
      (beforeResponse ++ .resp logoutId loggedOut :: (between ++ .req getId get :: (afterArrival ++
        .resp getId response :: later))))
    (wf : Wf (beforeResponse ++ .resp logoutId loggedOut :: (between ++ .req getId get ::
      (afterArrival ++ .resp getId response :: later))))
    (asked : .req logoutId logout ∈ beforeResponse)
    (isLogout : logout.method = ascii "POST" ∧ logout.target = ascii "/logout")
    (succeeded : loggedOut.status = 200)
    (isGet : get.method = ascii "GET") (sameToken : tokenOf get = tokenOf logout) :
    response.status ≠ 200 :=
  no_get_after_logout (snapshotDocs_produces initial produced) wf asked isLogout succeeded isGet
    sameToken

end theorems

/-! ## What a request does with the database -/

/-- A request for a document, written out: it starts a transaction, decides from the snapshot
whether the token may read, and answers. It commits nothing. If the database refuses to start a
transaction `retries + 1` times, the answer is that of a request that is denied. -/
theorem lower_readProcedure (settings : DocSettings) (retries : Nat) (token : Token)
    (doc : DocName) :
    Snapshot.lower retries ((readProcedure token doc).carryOut (carryOut settings)) =
      Snapshot.transact (readTransaction token doc)
        (fun
          | some (.content bytes) => .respond { status := 200, body := bytes }
          | _ => .respond forbidden)
        retries := by
  rw [readProcedure, Procedure.carryOut, carryOut, Atomic.run, Snapshot.lower_transaction]
  congr 1
  funext outcome
  rcases outcome with _ | _ | _ | _ | _ <;>
    exact Snapshot.lower_respond (Key := DocKey) (Value := DocValue) (Outcome := DocResult) retries _

/-! ## Why `share` and `unshare` write the token back -/

/-- `unshareTransaction` without the write of the token. -/
def unshareWithoutToken (token : Token) (doc : DocName) (user : UserName) :
    Transaction DocKey DocValue DocResult :=
  fun snapshot =>
    match readerOf (stateOf snapshot) token doc with
    | some _ =>
      .write
        {[DocKey.readers doc :=
          DocValue.readers (((stateOf snapshot).readersOf doc).filter (· ≠ user))]}
        .done
    | none => .done .denied

/-- It decides to write from the token, which it does not write: with the same readers and the token
revoked, it would be denied. So `Snapshot.produces_atomic` says nothing about it.

It is not a single action. Say that `user` has two valid tokens and is the only reader of `doc`.
A request removes `user` from the readers with the first token and gets its snapshot. Then a
logout with the first token commits and is answered. Then a request with the second token reads
`doc`, since the readers have not changed. Then the first request commits: its commit writes the
readers, the logout wrote the token, so there is no conflict. In the model, the removal needs a
valid token, so it is before the logout, and the read after the logout is denied. So this history
of the server is not one of the model. This paragraph is argued by hand, and not proved in Lean. -/
theorem unshareWithoutToken_reads_more (token : Token) (doc : DocName) (user : UserName) :
    ¬ (unshareWithoutToken token doc user).WritesWhatItReads := by
  intro writesWhatItReads
  let readers : GMap DocKey DocValue := {[DocKey.readers doc := DocValue.readers [user]]}
  have isReader (status : TokenStatus) :
      (stateOf (<[DocKey.token token := DocValue.token status]> readers)).readersOf doc =
        [user] := by
    simp [readersOf_stateOf, readers, DocValue.readers?]
  have status (status : TokenStatus) :
      (stateOf (<[DocKey.token token := DocValue.token status]> readers)).tokenStatus token =
        status := by
    simp [tokenStatus_stateOf, DocValue.token?]
  have decided := writesWhatItReads
    (<[DocKey.token token := DocValue.token (.valid user)]> readers)
    (<[DocKey.token token := DocValue.token .revoked]> readers)
    {[DocKey.readers doc := DocValue.readers []]} .done
    (by simp [unshareWithoutToken, readerOf, isReader, status])
    (fun key written => by
      simp only [GMap.mem_iff, GMap.lookup_singleton_iff] at written
      split at written
      · next same => subst same; simp
      · cases written)
  simp [unshareWithoutToken, readerOf, status] at decided

end Wandler.Docs
