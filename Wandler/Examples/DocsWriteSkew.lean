/-
Why `share` and `unshare` write the token back (`Wandler/Examples/DocsSnapshot.lean`).

They read the token, to know who asks, and change only the readers. Under snapshot isolation a
logout with the same token can commit between the snapshot and the commit of such a transaction:
the two do not write the same key. The change then happens with a token that is no longer valid.

* `unshareWithoutToken`: `unshareTransaction` without the write of the token. It does not write
  what it reads (`unshareWithoutToken_reads_more`), so `Snapshot.produces_atomic` says nothing
  about it.
* `lateUnshare`: a history that the server with it has, and the model does not. A user has two
  valid tokens and is the only reader of a document. A request with the first token takes the user
  off the readers. Before it is answered, a logout with the first token is answered, and then a
  request with the second token reads the document. In the model the removal needs a valid token,
  so it is before the logout, and the read is after the logout and finds no reader.

That the server has `lateUnshare` and that the model does not are argued by hand so far, and not
proved in Lean. What is here for it: the store, the history, and what the three requests do with
the database (`lower_unshareWithoutToken`, `lower_logout`, `lower_read`).
-/
module

public import Wandler.Examples.DocsSnapshot

@[expose] public section

noncomputable section

namespace Wandler.Docs

open Perennial

/-! ## The server without the write of the token -/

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
revoked, it would be denied. -/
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

/-- `carryOut`, with `unshareWithoutToken`. -/
def carryOutWithoutToken (settings : DocSettings) (action : DocAction)
    (next : DocResult →
      Procedure (Atomic.Action DocKey DocValue DocResult) (Atomic.Result DocResult Token)) :
    Procedure (Atomic.Action DocKey DocValue DocResult) (Atomic.Result DocResult Token) :=
  match action with
  | .unshare token doc user => Atomic.run (unshareWithoutToken token doc user) .denied next
  | action => carryOut settings action next

/-! ## The history -/

section history
variable (first second : Token) (user : UserName) (doc : DocName) (secret : Bytes)
  (unshareRequest logoutRequest readRequest : Request)

/-- `user` has two valid tokens and is the only reader of `doc`. -/
def twoTokens : GMap DocKey DocValue :=
  <[DocKey.token first := DocValue.token (.valid user)]>
    (<[DocKey.token second := DocValue.token (.valid user)]>
      (<[DocKey.readers doc := DocValue.readers [user]]>
        {[DocKey.content doc := DocValue.content secret]}))

def unshared : Response := { status := 200, body := ascii "Unshared\n" }
def loggedOut : Response := { status := 200, body := ascii "Logged out\n" }

/-- Three requests on three connections. The logout is answered before the request to read
arrives, and the request to take the user off the readers is answered last. -/
def lateUnshare : List Event :=
  [ .req ⟨1, 0⟩ unshareRequest,
    .req ⟨2, 0⟩ logoutRequest,
    .resp ⟨2, 0⟩ loggedOut,
    .req ⟨3, 0⟩ readRequest,
    .resp ⟨3, 0⟩ { status := 200, body := secret },
    .resp ⟨1, 0⟩ unshared ]

end history

/-! ## The server has it -/

section server
variable (settings : DocSettings) {first second : Token} {user : UserName} {doc : DocName}
  {secret : Bytes}

theorem lower_unshareWithoutToken (token : Token) (doc : DocName) (user : UserName) :
    Snapshot.lower 0
        ((unshareProcedure token doc user).carryOut (carryOutWithoutToken settings)) =
      Snapshot.attempt (unshareWithoutToken token doc user)
        (fun
          | some .done => .respond unshared
          | _ => .respond forbidden)
        (.respond forbidden) := by
  rw [unshareProcedure, Procedure.carryOut, carryOutWithoutToken, Snapshot.lower_run,
    Snapshot.transact]
  congr 1
  funext outcome
  rcases outcome with _ | _ | _ | _ | _ <;>
    exact Snapshot.lower_respond (Key := DocKey) (Value := DocValue) (Outcome := DocResult) 0 _

theorem lower_logout (token : Token) :
    Snapshot.lower 0 ((logoutProcedure token).carryOut (carryOutWithoutToken settings)) =
      Snapshot.attempt (logoutTransaction token)
        (fun
          | some .done => .respond loggedOut
          | _ => .respond forbidden)
        (.respond forbidden) := by
  rw [logoutProcedure, Procedure.carryOut, carryOutWithoutToken, carryOut, Snapshot.lower_run,
    Snapshot.transact]
  · congr 1
    funext outcome
    rcases outcome with _ | _ | _ | _ | _ <;>
      exact Snapshot.lower_respond (Key := DocKey) (Value := DocValue) (Outcome := DocResult) 0 _
  · intro _ _ _ eq
    cases eq

theorem lower_read (token : Token) (doc : DocName) :
    Snapshot.lower 0 ((readProcedure token doc).carryOut (carryOutWithoutToken settings)) =
      Snapshot.attempt (readTransaction token doc)
        (fun
          | some (.content bytes) => .respond { status := 200, body := bytes }
          | _ => .respond forbidden)
        (.respond forbidden) := by
  rw [readProcedure, Procedure.carryOut, carryOutWithoutToken, carryOut, Snapshot.lower_run,
    Snapshot.transact]
  · congr 1
    funext outcome
    rcases outcome with _ | _ | _ | _ | _ <;>
      exact Snapshot.lower_respond (Key := DocKey) (Value := DocValue) (Outcome := DocResult) 0 _
  · intro _ _ _ eq
    cases eq

section stores
variable (first second : Token) (user : UserName) (doc : DocName) (secret : Bytes)

/-- At the start, the request with the first token may take the user off the readers. -/
theorem unshare_at_start :
    unshareWithoutToken first doc user (twoTokens first second user doc secret) =
      .write {[DocKey.readers doc := DocValue.readers []]} .done := by
  have status : (stateOf (twoTokens first second user doc secret)).tokenStatus first =
      .valid user := by
    simp [tokenStatus_stateOf, twoTokens, DocValue.token?]
  have readers : (stateOf (twoTokens first second user doc secret)).readersOf doc = [user] := by
    simp [readersOf_stateOf, twoTokens, DocValue.readers?]
  simp [unshareWithoutToken, readerOf, status, readers]

theorem logout_at_start :
    logoutTransaction first (twoTokens first second user doc secret) =
      .write {[DocKey.token first := DocValue.token .revoked]} .done := by
  have status : (stateOf (twoTokens first second user doc secret)).tokenStatus first =
      .valid user := by
    simp [tokenStatus_stateOf, twoTokens, DocValue.token?]
  simp [logoutTransaction, status]

/-- After the logout with the first token, the second token still reads the document. -/
theorem read_after_logout (differ : first ≠ second) :
    readTransaction second doc
        ({[DocKey.token first := DocValue.token .revoked]} ∪
          twoTokens first second user doc secret) =
      .done (.content secret) := by
  have status : (stateOf ({[DocKey.token first := DocValue.token .revoked]} ∪
      twoTokens first second user doc secret)).tokenStatus second = .valid user := by
    simp [tokenStatus_stateOf, twoTokens, DocValue.token?, differ]
  have readers : (stateOf ({[DocKey.token first := DocValue.token .revoked]} ∪
      twoTokens first second user doc secret)).readersOf doc = [user] := by
    simp [readersOf_stateOf, twoTokens, DocValue.readers?]
  have content : (stateOf ({[DocKey.token first := DocValue.token .revoked]} ∪
      twoTokens first second user doc secret)).content doc = secret := by
    simp [content_stateOf, twoTokens, DocValue.content?]
  simp [readTransaction, readerOf, status, readers, content]

end stores

/-- The server with `unshareWithoutToken` has the history: the logout commits between the snapshot
and the commit of the removal, and the two do not write the same key. -/
theorem lateUnshare_under_snapshot (procedureOf : Request → Procedure DocAction DocResult)
    {unshareRequest logoutRequest readRequest : Request} (differ : first ≠ second)
    (unshares : procedureOf unshareRequest = unshareProcedure first doc user)
    (logsOut : procedureOf logoutRequest = logoutProcedure first)
    (reads : procedureOf readRequest = readProcedure second doc) :
    (Snapshot.app (twoTokens first second user doc secret) fun request =>
      Snapshot.lower 0
        ((procedureOf request).carryOut (carryOutWithoutToken settings))).Produces
      (lateUnshare secret unshareRequest logoutRequest readRequest) := by
  let server := Snapshot.app (twoTokens first second user doc secret) fun request =>
    Snapshot.lower 0 ((procedureOf request).carryOut (carryOutWithoutToken settings))
  have doesUnshare : server.procedure unshareRequest = _ :=
    (congrArg (fun procedure =>
      Snapshot.lower 0 (procedure.carryOut (carryOutWithoutToken settings))) unshares).trans
      (lower_unshareWithoutToken settings first doc user)
  have doesLogout : server.procedure logoutRequest = _ :=
    (congrArg (fun procedure =>
      Snapshot.lower 0 (procedure.carryOut (carryOutWithoutToken settings))) logsOut).trans
      (lower_logout settings first)
  have doesRead : server.procedure readRequest = _ :=
    (congrArg (fun procedure =>
      Snapshot.lower 0 (procedure.carryOut (carryOutWithoutToken settings))) reads).trans
      (lower_read settings second doc)
  have r0 : server.Run [] { store := twoTokens first second user doc secret, commits := [] }
    (fun _ => none) := .start
  have r1 := App.Run.requestArrives ⟨1, 0⟩ unshareRequest r0
  have r2 := App.Run.requestArrives ⟨2, 0⟩ logoutRequest r1
  rw [doesUnshare, doesLogout] at r2
  -- both transactions start, with the first token valid
  have r3 := App.Run.actionHappens (A := server) (requestId := ⟨1, 0⟩) (action := .begin) r2
    (by simp [App.Pending.set]; rfl) Snapshot.Step.begin
  have r4 := App.Run.actionHappens (A := server) (requestId := ⟨2, 0⟩) (action := .begin) r3
    (by simp [App.Pending.set]; rfl) Snapshot.Step.begin
  -- the logout commits and is answered
  have r5 := App.Run.actionHappens (A := server) (requestId := ⟨2, 0⟩)
    (action := .commit 0 {[DocKey.token first := DocValue.token .revoked]})
    (result := .committed) r4
    (by simp [App.Pending.set, logout_at_start]; rfl)
    (Snapshot.Step.commit (by simp [Snapshot.NoConflict]))
  have r6 := App.Run.responseLeaves (requestId := ⟨2, 0⟩) (response := loggedOut) r5
    (by simp [App.Pending.set])
  -- the second token reads the document
  have r7 := App.Run.requestArrives ⟨3, 0⟩ readRequest r6
  rw [doesRead] at r7
  have r8 := App.Run.actionHappens (A := server) (requestId := ⟨3, 0⟩) (action := .begin) r7
    (by simp [App.Pending.set]; rfl) Snapshot.Step.begin
  have r9 := App.Run.responseLeaves (requestId := ⟨3, 0⟩)
    (response := { status := 200, body := secret }) r8
    (by simp [App.Pending.set, read_after_logout _ _ _ _ _ differ])
  -- the removal commits: the logout wrote the token, and it writes the readers
  have r10 := App.Run.actionHappens (A := server) (requestId := ⟨1, 0⟩)
    (action := .commit 0 {[DocKey.readers doc := DocValue.readers []]})
    (result := .committed) r9
    (by simp [App.Pending.set, unshare_at_start]; rfl)
    (Snapshot.Step.commit (by
      intro other isLater key written
      simp only [List.drop_zero, List.nil_append, List.mem_singleton] at isLater
      subst isLater
      simp only [GMap.mem_iff, GMap.lookup_singleton_iff] at written ⊢
      split at written
      · next same => subst same; simp
      · cases written))
  have r11 := App.Run.responseLeaves (requestId := ⟨1, 0⟩) (response := unshared) r10
    (by simp [App.Pending.set])
  exact ⟨_, _, _, r11, rfl⟩

end server

end Wandler.Docs
