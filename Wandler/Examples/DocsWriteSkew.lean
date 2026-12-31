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

end server

end Wandler.Docs
