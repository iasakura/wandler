/-
The document application with its data in a database with snapshot isolation (examples/docssnap):
its transactions, and why its histories are those of the model of `Wandler/Examples/Docs.lean`.

The tables are those of examples/docsdb, and `Docs.Stores` of `Wandler/Examples/DocsDb.lean` says
which state of the model a database stands for (`Holds`).

    passwords      NAME     the password of the user NAME
    contents       DOC      the content of the document DOC
    readers/DOC    NAME     anything, if the user NAME may read DOC
    sessions       TOKEN    a byte and the name of the user, or nothing after a logout

What differs from examples/docsdb is what a transaction has to write. Under snapshot isolation the
database does not check at the commit what the transaction has read. So a transaction that changes
something because of what it read writes back the rows that it read, with the values that they
have (`Transaction.WritesWhatItReads`): `share` and `unshare` write back the session and the row
that makes the sender a reader, and `login` writes back the password. Reading a document changes
nothing, and writes nothing.

* `transactions`: what a request does, with one transaction for each action of the model.
* `snapDocs_produces`: every HTTP history of the server that runs these transactions on the database
  of `Wandler/App/Snapshot.lean`, and tries each up to `retries + 1` times, is a history of the
  model with the passwords and the initial state that the database holds at the start.

The proof that the code of examples/docssnap runs these transactions is in
`Wandler/Examples/DocsSnapProof.lean`.
-/
module

public import Wandler.App.Snapshot
public import Wandler.Examples.DocsDb
public import Wandler.Examples.DocsHistory
public import Wandler.SnapKv.Impl

@[expose] public section

noncomputable section

namespace Wandler.DocsSnap

open Perennial Docs

/-! ## What a database stands for -/

/-- What a database that keeps no trace of removed keys would hold: the keys of `store` that have a
value. -/
def present (store : SnapStore) : KvStore :=
  ⟨fun key => store.valueOf key, store.domList, fun key isSome =>
    (GMap.mem_dom_list store key).2 (by
      unfold SnapStore.valueOf at isSome
      cases looked : store !! key with
      | none => rw [looked] at isSome; cases isSome
      | some _ => rfl)⟩

theorem present_lookup (store : SnapStore) (key : SnapKey) :
    present store !! key = store.valueOf key := rfl

theorem present_insert_some (store : SnapStore) (key : SnapKey) (value : GoString) :
    present (<[key := some value]> store) = <[key := value]> (present store) := by
  apply GMap.ext
  intro other
  show ((<[key := some value]> store) !! other).join = (<[key := value]> (present store)) !! other
  rw [GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff]
  split <;> rfl

theorem present_insert_none (store : SnapStore) (key : SnapKey) :
    present (<[key := none]> store) = (present store).delete key := by
  apply GMap.ext
  intro other
  show ((<[key := none]> store) !! other).join = ((present store).delete key) !! other
  rw [GMap.lookup_insert_eq_iff, GMap.lookup_delete_iff]
  split <;> rfl

/-- Writing a key back does not change what the database stands for. -/
theorem present_insert_same {store : SnapStore} {key : SnapKey} {value : GoString}
    (has : store.valueOf key = some value) :
    present (<[key := some value]> store) = present store := by
  rw [present_insert_some, GMap.insert_id _ _ _ has]

/-- The database `store` stands for the state `state` of the model with the settings `settings`. -/
abbrev Holds (settings : DocSettings) (store : SnapStore) (state : DocState) : Prop :=
  Stores settings (present store) state

/-! ## What the transactions read -/

/-- The session of `token` in `view`, if the token is valid: a byte and the name of the user. -/
def sessionIn (view : SnapStore) (token : Token) : Option Bytes :=
  match view.valueOf (ascii "sessions", token) with
  | some (first :: user) => some (first :: user)
  | _ => none

/-- The session of `token`, and what the table of `doc` has for its user, if the token is valid and
the user may read `doc`. -/
def readerIn (view : SnapStore) (token : Token) (doc : DocName) : Option (Bytes × Bytes) :=
  match sessionIn view token with
  | none => none
  | some session =>
    match view.valueOf (ascii "readers/" ++ doc, session.drop 1) with
    | none => none
    | some mark => some (session, mark)

theorem sessionIn_some {view : SnapStore} {token : Token} {session : Bytes}
    (found : sessionIn view token = some session) :
    ∃ (first : Byte) (user : UserName), session = first :: user ∧
      view.valueOf (ascii "sessions", token) = some (first :: user) := by
  unfold sessionIn at found
  split at found
  · next first user looked => cases found; exact ⟨first, user, rfl, looked⟩
  · cases found

theorem readerIn_some {view : SnapStore} {token : Token} {doc : DocName} {session mark : Bytes}
    (found : readerIn view token doc = some (session, mark)) :
    ∃ (first : Byte) (user : UserName), session = first :: user ∧
      view.valueOf (ascii "sessions", token) = some (first :: user) ∧
      view.valueOf (ascii "readers/" ++ doc, user) = some mark := by
  unfold readerIn at found
  split at found
  · cases found
  · next valid isSession =>
    obtain ⟨first, user, rfl, looked⟩ := sessionIn_some isSession
    split at found
    · cases found
    · next isReader => cases found; exact ⟨first, user, rfl, looked, isReader⟩

/-- A token with which `readerIn` finds a reader may read the document, in the model. -/
theorem Holds.mayRead {settings : DocSettings} {view : SnapStore} {state : DocState}
    (holds : Holds settings view state) {token : Token} {doc : DocName} {session mark : Bytes}
    (found : readerIn view token doc = some (session, mark)) : MayRead state token doc := by
  obtain ⟨first, user, -, isSession, isReader⟩ := readerIn_some found
  exact Stores.mayRead holds (first := first) (user := user) isSession
    (by rw [present_lookup, isReader]; rfl)

/-! ## The transactions -/

/-- The rows that a transaction writes back when it has read `session` for `token` and `mark` for
the user of the session in the table of `doc`. -/
def kept (token : Token) (doc : DocName) (session mark : Bytes) : SnapStore :=
  <[(ascii "readers/" ++ doc, session.drop 1) := some mark]>
    (<[(ascii "sessions", token) := some session]> ∅)

def readTransaction (token : Token) (doc : DocName) :
    Transaction SnapKey (Option GoString) DocResult :=
  fun view : SnapStore =>
    match readerIn view token doc with
    | some _ => .done (.content ((view.valueOf (ascii "contents", doc)).getD []))
    | none => .done .denied

/-- A login with a token that the server chose. A token that the table of sessions has is not
issued again. -/
def loginTransaction (user : UserName) (password : Password) (newToken : Token) :
    Transaction SnapKey (Option GoString) DocResult :=
  fun view : SnapStore =>
    if view.valueOf (ascii "passwords", user) = some password ∧
        view.valueOf (ascii "sessions", newToken) = none then
      .write
        (<[(ascii "sessions", newToken) := some (ascii "+" ++ user)]>
          (<[(ascii "passwords", user) := some password]> ∅))
        (.issued newToken)
    else .done .denied

def logoutTransaction (token : Token) : Transaction SnapKey (Option GoString) DocResult :=
  fun view =>
    match sessionIn view token with
    | some _ => .write (<[(ascii "sessions", token) := some []]> ∅) .done
    | none => .done .denied

def shareTransaction (token : Token) (doc : DocName) (user : UserName) :
    Transaction SnapKey (Option GoString) DocResult :=
  fun view =>
    match readerIn view token doc with
    | some (session, mark) =>
      .write (<[(ascii "readers/" ++ doc, user) := some []]> (kept token doc session mark)) .done
    | none => .done .denied

def unshareTransaction (token : Token) (doc : DocName) (user : UserName) :
    Transaction SnapKey (Option GoString) DocResult :=
  fun view =>
    match readerIn view token doc with
    | some (session, mark) =>
      .write (<[(ascii "readers/" ++ doc, user) := none]> (kept token doc session mark)) .done
    | none => .done .denied

/-! ## What the transactions decide, from what they read -/

section decisions
variable {view : SnapStore} {token : Token} {doc : DocName}

theorem sessionIn_invalid
    (invalid : view.valueOf (ascii "sessions", token) = none ∨
      view.valueOf (ascii "sessions", token) = some []) : sessionIn view token = none := by
  unfold sessionIn
  rcases invalid with absent | empty
  · rw [absent]
  · rw [empty]

theorem sessionIn_valid {session : Bytes}
    (valid : view.valueOf (ascii "sessions", token) = some session) (nonempty : session ≠ []) :
    sessionIn view token = some session := by
  unfold sessionIn
  rw [valid]
  cases session with
  | nil => exact absurd rfl nonempty
  | cons first user => rfl

theorem logoutTransaction_denied (invalid : sessionIn view token = none) :
    logoutTransaction token view = .done .denied := by
  unfold logoutTransaction
  rw [invalid]

theorem logoutTransaction_done {session : Bytes} (valid : sessionIn view token = some session) :
    logoutTransaction token view = .write (<[(ascii "sessions", token) := some []]> ∅) .done := by
  unfold logoutTransaction
  rw [valid]

theorem readerIn_invalid (invalid : sessionIn view token = none) :
    readerIn view token doc = none := by
  unfold readerIn
  rw [invalid]

theorem readerIn_of_session {session : Bytes} (valid : sessionIn view token = some session) :
    readerIn view token doc =
      (view.valueOf (ascii "readers/" ++ doc, session.drop 1)).map fun mark => (session, mark) := by
  unfold readerIn
  rw [valid]
  simp only
  cases looked : view.valueOf (ascii "readers/" ++ doc, session.drop 1) <;> rfl

theorem readTransaction_allowed {found : Bytes × Bytes}
    (allowed : readerIn view token doc = some found) :
    readTransaction token doc view =
      .done (.content ((view.valueOf (ascii "contents", doc)).getD [])) := by
  unfold readTransaction
  rw [allowed]

theorem readTransaction_denied (denied : readerIn view token doc = none) :
    readTransaction token doc view = .done .denied := by
  unfold readTransaction
  rw [denied]

theorem shareTransaction_allowed {user : UserName} {session mark : Bytes}
    (allowed : readerIn view token doc = some (session, mark)) :
    shareTransaction token doc user view =
      .write (<[(ascii "readers/" ++ doc, user) := some []]> (kept token doc session mark))
        .done := by
  unfold shareTransaction
  rw [allowed]

theorem shareTransaction_denied {user : UserName} (denied : readerIn view token doc = none) :
    shareTransaction token doc user view = .done .denied := by
  unfold shareTransaction
  rw [denied]

theorem unshareTransaction_allowed {user : UserName} {session mark : Bytes}
    (allowed : readerIn view token doc = some (session, mark)) :
    unshareTransaction token doc user view =
      .write (<[(ascii "readers/" ++ doc, user) := none]> (kept token doc session mark))
        .done := by
  unfold unshareTransaction
  rw [allowed]

theorem unshareTransaction_denied {user : UserName} (denied : readerIn view token doc = none) :
    unshareTransaction token doc user view = .done .denied := by
  unfold unshareTransaction
  rw [denied]

theorem loginTransaction_allowed {user : UserName} {password : Password} {newToken : Token}
    (right : view.valueOf (ascii "passwords", user) = some password)
    (unused : view.valueOf (ascii "sessions", newToken) = none) :
    loginTransaction user password newToken view =
      .write
        (<[(ascii "sessions", newToken) := some (ascii "+" ++ user)]>
          (<[(ascii "passwords", user) := some password]> ∅))
        (.issued newToken) := by
  unfold loginTransaction
  rw [ite_eq_left ⟨right, unused⟩]

theorem loginTransaction_denied {user : UserName} {password : Password} {newToken : Token}
    (denied : ¬ (view.valueOf (ascii "passwords", user) = some password ∧
      view.valueOf (ascii "sessions", newToken) = none)) :
    loginTransaction user password newToken view = .done .denied := by
  unfold loginTransaction
  rw [ite_eq_right denied]

end decisions

/-! ## The server -/

/-- How an action of the model is carried out: by its transaction. A login first chooses a token.
An action whose transaction did not happen is `denied`, which the model allows for every action. -/
def carryOut (action : DocAction)
    (next : DocResult → Procedure (Atomic.Action SnapKey (Option GoString) DocResult)
      (Atomic.Result DocResult Token)) :
    Procedure (Atomic.Action SnapKey (Option GoString) DocResult)
      (Atomic.Result DocResult Token) :=
  match action with
  | .login user password =>
    .perform .choose fun
      | .chosen newToken => Atomic.run (loginTransaction user password newToken) .denied next
      | _ => next .denied
  | .logout token => Atomic.run (logoutTransaction token) .denied next
  | .read token doc => Atomic.run (readTransaction token doc) .denied next
  | .share token doc user => Atomic.run (shareTransaction token doc user) .denied next
  | .unshare token doc user => Atomic.run (unshareTransaction token doc user) .denied next

/-- What a request does: what `docProcedure` says, with a transaction for each action. -/
def transactions (request : Request) :
    Procedure (Atomic.Action SnapKey (Option GoString) DocResult)
      (Atomic.Result DocResult Token) :=
  (docProcedure request).carryOut carryOut

/-- The server over a database with snapshot isolation that holds `store` at the start. It tries a
transaction up to `retries + 1` times. -/
abbrev snapDocs (store : SnapStore) (retries : Nat) : App :=
  Snapshot.app store fun request => Snapshot.lower retries (transactions request)

/-! ## Each transaction is its action of the model -/

/-- With the rows that were read written back, the database stands for the same state. -/
theorem present_kept {view : SnapStore} {token : Token} {doc : DocName} {session mark : Bytes}
    (found : readerIn view token doc = some (session, mark)) :
    present (kept token doc session mark ∪ view) = present view := by
  obtain ⟨first, user, rfl, isSession, isReader⟩ := readerIn_some found
  unfold kept
  rw [← GMap.insert_union_l, ← GMap.insert_union_l, GMap.mapEmpty_union]
  have sessionKept : present (<[(ascii "sessions", token) := some (first :: user)]> view) =
      present view := present_insert_same isSession
  rw [present_insert_some, sessionKept]
  exact GMap.insert_id _ _ _ isReader

section does
variable (settings : DocSettings) (procedureOf : Request → Procedure DocAction DocResult)

theorem readTransaction_does (token : Token) (doc : DocName) :
    (readTransaction token doc).Does (docApp settings procedureOf) (Holds settings)
      (.read token doc) where
  done view state outcome holds decided := by
    unfold readTransaction at decided
    split at decided <;> cases decided
    · next found =>
      have content : state.content doc =
          (SnapStore.valueOf view (ascii "contents", doc)).getD [] := holds.content doc
      rw [← content]
      exact .read (holds.mayRead found)
    · exact .denied
  write view writes state outcome holds decided := by
    unfold readTransaction at decided
    split at decided <;> cases decided

theorem loginTransaction_does (user : UserName) (password : Password) (newToken : Token) :
    (loginTransaction user password newToken).Does (docApp settings procedureOf) (Holds settings)
      (.login user password) where
  done view state outcome holds decided := by
    unfold loginTransaction at decided
    split at decided <;> cases decided
    exact .denied
  write view writes state outcome holds decided := by
    unfold loginTransaction at decided
    split at decided <;> cases decided
    next allowed =>
      obtain ⟨isRight, unused⟩ := allowed
      have right : settings.passwordOf user = some password := by
        rw [holds.password user, present_lookup]; exact isRight
      have isUnused : state.tokenStatus newToken = .unused := by
        rw [holds.token newToken, present_lookup, unused]
        rfl
      refine ⟨_, .login right isUnused, ?_⟩
      show Stores settings (present _) _
      rw [← GMap.insert_union_l, ← GMap.insert_union_l, GMap.mapEmpty_union, present_insert_some,
        present_insert_same isRight]
      exact Stores.setSession holds newToken (ascii "+" ++ user)

theorem logoutTransaction_does (token : Token) :
    (logoutTransaction token).Does (docApp settings procedureOf) (Holds settings)
      (.logout token) where
  done view state outcome holds decided := by
    unfold logoutTransaction at decided
    split at decided <;> cases decided
    exact .denied
  write view writes state outcome holds decided := by
    unfold logoutTransaction at decided
    split at decided <;> cases decided
    next session found =>
      obtain ⟨first, user, rfl, isSession⟩ := sessionIn_some found
      have valid : state.tokenStatus token = .valid user := by
        rw [holds.token token, present_lookup, isSession]
        rfl
      refine ⟨_, .logout valid, ?_⟩
      show Stores settings (present _) _
      rw [← GMap.insert_union_l, GMap.mapEmpty_union, present_insert_some]
      exact Stores.setSession holds token []

theorem shareTransaction_does (token : Token) (doc : DocName) (user : UserName) :
    (shareTransaction token doc user).Does (docApp settings procedureOf) (Holds settings)
      (.share token doc user) where
  done view state outcome holds decided := by
    unfold shareTransaction at decided
    split at decided <;> cases decided
    exact .denied
  write view writes state outcome holds decided := by
    unfold shareTransaction at decided
    split at decided <;> cases decided
    next session mark found =>
      refine ⟨_, .share (holds.mayRead found), ?_⟩
      show Stores settings (present _) _
      rw [← GMap.insert_union_l, present_insert_some, present_kept found]
      exact Stores.share holds doc user []

theorem unshareTransaction_does (token : Token) (doc : DocName) (user : UserName) :
    (unshareTransaction token doc user).Does (docApp settings procedureOf) (Holds settings)
      (.unshare token doc user) where
  done view state outcome holds decided := by
    unfold unshareTransaction at decided
    split at decided <;> cases decided
    exact .denied
  write view writes state outcome holds decided := by
    unfold unshareTransaction at decided
    split at decided <;> cases decided
    next session mark found =>
      refine ⟨_, .unshare (holds.mayRead found), ?_⟩
      show Stores settings (present _) _
      rw [← GMap.insert_union_l, present_insert_none, present_kept found]
      exact Stores.unshare holds doc user

/-- `carryOut` carries out every action of the model. -/
theorem carryOut_does (store : SnapStore)
    (lowerProcedure : Request →
      Procedure (Atomic.Action SnapKey (Option GoString) DocResult)
        (Atomic.Result DocResult Token))
    (action : DocAction)
    (next : DocResult → Procedure (Atomic.Action SnapKey (Option GoString) DocResult)
      (Atomic.Result DocResult Token))
    (upperNext : DocResult → Procedure DocAction DocResult)
    (rest : ∀ result : DocResult,
      Implements (Atomic.app store lowerProcedure) (docApp settings procedureOf) (Holds settings)
        (next result) (upperNext result)) :
    Implements (Atomic.app store lowerProcedure) (docApp settings procedureOf) (Holds settings)
      (carryOut action next) (.perform action upperNext) := by
  have mayFail (action : DocAction) (state : DocState) :
      (docApp settings procedureOf).step state action .denied state := .denied
  cases action with
  | login user password =>
    rw [carryOut]
    refine Atomic.choose_implements (Key := SnapKey) (upper := docApp settings procedureOf)
      fun newToken => ?_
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

theorem mem_insert_self (store : SnapStore) (key : SnapKey) (value : Option GoString) :
    key ∈ <[key := value]> store := by
  rw [GMap.mem_iff, GMap.lookup_insert]
  rfl

theorem mem_insert_of_mem {store : SnapStore} {key other : SnapKey} (value : Option GoString)
    (isIn : other ∈ store) : other ∈ <[key := value]> store := by
  rw [GMap.mem_iff, GMap.lookup_insert_eq_iff]
  split
  · rfl
  · exact isIn

theorem readTransaction_writesWhatItReads (token : Token) (doc : DocName) :
    (readTransaction token doc).WritesWhatItReads := by
  intro snapshot current writes outcome decided same
  unfold readTransaction at decided
  split at decided <;> cases decided

theorem loginTransaction_writesWhatItReads (user : UserName) (password : Password)
    (newToken : Token) : (loginTransaction user password newToken).WritesWhatItReads :=
  Transaction.writesWhatItReads_of_keys [(ascii "passwords", user), (ascii "sessions", newToken)]
    (fun snapshot current same => by
      have samePassword := same (ascii "passwords", user) (by simp)
      have sameSession := same (ascii "sessions", newToken) (by simp)
      unfold loginTransaction SnapStore.valueOf
      rw [samePassword, sameSession])
    (fun snapshot writes outcome decided key isRead => by
      unfold loginTransaction at decided
      split at decided <;> cases decided
      simp only [List.mem_cons, List.not_mem_nil, or_false] at isRead
      rcases isRead with rfl | rfl
      · exact mem_insert_of_mem _ (mem_insert_self _ _ _)
      · exact mem_insert_self _ _ _)

theorem logoutTransaction_writesWhatItReads (token : Token) :
    (logoutTransaction token).WritesWhatItReads :=
  Transaction.writesWhatItReads_of_keys [(ascii "sessions", token)]
    (fun snapshot current same => by
      simp only [logoutTransaction, sessionIn, SnapStore.valueOf,
        same (ascii "sessions", token) (by simp)])
    (fun snapshot writes outcome decided key isRead => by
      unfold logoutTransaction at decided
      split at decided <;> cases decided
      simp only [List.mem_cons, List.not_mem_nil, or_false] at isRead
      subst isRead
      exact mem_insert_self _ _ _)

/-- A store that has the rows that `readerIn` read finds the same reader. -/
theorem readerIn_of_kept {snapshot current : SnapStore} {token : Token} {doc : DocName}
    {session mark : Bytes} (found : readerIn snapshot token doc = some (session, mark))
    (same : ∀ key : SnapKey, key ∈ kept token doc session mark → current !! key = snapshot !! key) :
    readerIn current token doc = some (session, mark) := by
  obtain ⟨first, user, rfl, isSession, isReader⟩ := readerIn_some found
  have sessionNow : current.valueOf (ascii "sessions", token) = some (first :: user) := by
    rw [SnapStore.valueOf, same _ (mem_insert_of_mem _ (mem_insert_self _ _ _))]
    exact isSession
  have readerNow : current.valueOf (ascii "readers/" ++ doc, user) = some mark := by
    rw [SnapStore.valueOf, same (ascii "readers/" ++ doc, user) (mem_insert_self _ _ _)]
    exact isReader
  simp only [readerIn, sessionIn, sessionNow, List.drop_succ_cons, List.drop_zero, readerNow]

theorem shareTransaction_writesWhatItReads (token : Token) (doc : DocName) (user : UserName) :
    (shareTransaction token doc user).WritesWhatItReads := by
  intro snapshot current writes outcome decided same
  unfold shareTransaction at decided
  split at decided <;> cases decided
  next session mark found =>
    have again := readerIn_of_kept (current := current) found fun key isKept =>
      same key (mem_insert_of_mem _ isKept)
    simp only [shareTransaction, again]

theorem unshareTransaction_writesWhatItReads (token : Token) (doc : DocName) (user : UserName) :
    (unshareTransaction token doc user).WritesWhatItReads := by
  intro snapshot current writes outcome decided same
  unfold unshareTransaction at decided
  split at decided <;> cases decided
  next session mark found =>
    have again := readerIn_of_kept (current := current) found fun key isKept =>
      same key (mem_insert_of_mem _ isKept)
    simp only [unshareTransaction, again]

/-- Every transaction of the server writes what it reads. -/
theorem transactions_writeWhatTheyRead (request : Request) :
    (transactions request).AllActions Atomic.Action.WritesWhatItReads := by
  refine carryOut_allActions (fun action next rest => ?_) (docProcedure request)
  cases action with
  | login user password =>
    exact ⟨trivial, fun result => by
      cases result with
      | chosen newToken =>
        exact Atomic.run_allActions (loginTransaction_writesWhatItReads user password newToken)
          trivial rest
      | _ => exact rest _⟩
  | logout token =>
    exact Atomic.run_allActions (logoutTransaction_writesWhatItReads token) trivial rest
  | read token doc =>
    exact Atomic.run_allActions (readTransaction_writesWhatItReads token doc) trivial rest
  | share token doc user =>
    exact Atomic.run_allActions (shareTransaction_writesWhatItReads token doc user) trivial rest
  | unshare token doc user =>
    exact Atomic.run_allActions (unshareTransaction_writesWhatItReads token doc user) trivial rest

/-! ## The theorem -/

/-- Every HTTP history of the server over a database with snapshot isolation is one of the model
with the passwords and the initial state that the database holds at the start. -/
theorem snapDocs_produces (store : SnapStore) (retries : Nat) {history : List Event}
    (produced : (snapDocs store retries).Produces history) :
    (docApp (settingsOf (present store)) docProcedure).Produces history :=
  produces_of_implements (lower := Atomic.app store transactions)
    (Holds (settingsOf (present store))) (stores_stateOf (present store))
    (fun request =>
      show Implements (Atomic.app store transactions)
          (docApp (settingsOf (present store)) docProcedure) (Holds (settingsOf (present store)))
          ((docProcedure request).carryOut carryOut) (docProcedure request) from
        carryOut_implements (lower := Atomic.app store transactions)
          (upper := docApp (settingsOf (present store)) docProcedure) (how := carryOut)
          (carryOut_does (settingsOf (present store)) docProcedure store transactions)
          (docProcedure request))
    (Snapshot.produces_atomic store retries transactions transactions_writeWhatTheyRead produced)

/-! ## What a request does with the database

The procedures of the model, written out for the proofs of the handlers. A request whose
transaction has an unknown outcome stops (`stopped`). -/

/-- What is left for a request whose transaction has an unknown outcome: nothing that it can do. -/
def stopped : Procedure (Snapshot.Action SnapKey (Option GoString))
    (Snapshot.Result SnapKey (Option GoString) Token) :=
  .perform .stop fun _ => .respond forbidden

/-- What a request answers when its transaction has returned `outcome`, or has not happened
(`none`). -/
abbrev Next : Type :=
  Option DocResult → Procedure (Snapshot.Action SnapKey (Option GoString))
    (Snapshot.Result SnapKey (Option GoString) Token)

def readNext : Next
  | some (.content bytes) => .respond { status := 200, body := bytes }
  | _ => .respond forbidden

def loginNext : Next
  | some (.issued token) => .respond (loggedIn token)
  | _ => .respond forbidden

def logoutNext : Next
  | some .done => .respond { status := 200, body := ascii "Logged out\n" }
  | _ => .respond forbidden

def shareNext : Next
  | some .done => .respond { status := 200, body := ascii "Shared\n" }
  | _ => .respond forbidden

def unshareNext : Next
  | some .done => .respond { status := 200, body := ascii "Unshared\n" }
  | _ => .respond forbidden

section lower
variable (retries : Nat)

/-- A request that the server answers without a transaction. -/
theorem lower_respond (response : Response) :
    Snapshot.lower retries
        ((Procedure.respond response : Procedure DocAction DocResult).carryOut carryOut) =
      (.respond response : Procedure (Snapshot.Action SnapKey (Option GoString))
        (Snapshot.Result SnapKey (Option GoString) Token)) := by
  rw [Procedure.carryOut, Snapshot.lower_respond]

theorem lower_read (token : Token) (doc : DocName) :
    Snapshot.lower retries ((readProcedure token doc).carryOut carryOut) =
      Snapshot.transact (readTransaction token doc) readNext stopped retries := by
  rw [readProcedure, Procedure.carryOut, carryOut, Snapshot.lower_run]
  congr 1
  funext outcome
  rcases outcome with _ | _ | _ | _ | _ <;>
    exact Snapshot.lower_respond (Key := SnapKey) (Value := Option GoString) (Outcome := DocResult)
      retries _

theorem lower_logout (token : Token) :
    Snapshot.lower retries ((logoutProcedure token).carryOut carryOut) =
      Snapshot.transact (logoutTransaction token) logoutNext stopped retries := by
  rw [logoutProcedure, Procedure.carryOut, carryOut, Snapshot.lower_run]
  congr 1
  funext outcome
  rcases outcome with _ | _ | _ | _ | _ <;>
    exact Snapshot.lower_respond (Key := SnapKey) (Value := Option GoString) (Outcome := DocResult)
      retries _

theorem lower_share (token : Token) (doc : DocName) (user : UserName) :
    Snapshot.lower retries ((shareProcedure token doc user).carryOut carryOut) =
      Snapshot.transact (shareTransaction token doc user) shareNext stopped retries := by
  rw [shareProcedure, Procedure.carryOut, carryOut, Snapshot.lower_run]
  congr 1
  funext outcome
  rcases outcome with _ | _ | _ | _ | _ <;>
    exact Snapshot.lower_respond (Key := SnapKey) (Value := Option GoString) (Outcome := DocResult)
      retries _

theorem lower_unshare (token : Token) (doc : DocName) (user : UserName) :
    Snapshot.lower retries ((unshareProcedure token doc user).carryOut carryOut) =
      Snapshot.transact (unshareTransaction token doc user) unshareNext stopped retries := by
  rw [unshareProcedure, Procedure.carryOut, carryOut, Snapshot.lower_run]
  congr 1
  funext outcome
  rcases outcome with _ | _ | _ | _ | _ <;>
    exact Snapshot.lower_respond (Key := SnapKey) (Value := Option GoString) (Outcome := DocResult)
      retries _

/-- What a login does when it has chosen: its transaction with the token, or nothing if it got no
token, which does not happen. -/
def loginChosen (user : UserName) (password : Password) :
    Snapshot.Result SnapKey (Option GoString) Token →
    Procedure (Snapshot.Action SnapKey (Option GoString))
      (Snapshot.Result SnapKey (Option GoString) Token)
  | .chosen newToken =>
    Snapshot.transact (loginTransaction user password newToken) loginNext stopped retries
  | _ => .respond forbidden

/-- A login chooses a token, and then runs its transaction with it. -/
theorem lower_login (user : UserName) (password : Password) :
    Snapshot.lower retries ((loginProcedure user password).carryOut carryOut) =
      .perform .choose (loginChosen retries user password) := by
  rw [loginProcedure, Procedure.carryOut, carryOut, Snapshot.lower]
  congr 1
  funext result
  cases result with
  | chosen newToken =>
    simp only [loginChosen]
    rw [Snapshot.lower_run]
    congr 1
    funext outcome
    rcases outcome with _ | _ | _ | _ | _ <;>
      exact Snapshot.lower_respond (Key := SnapKey) (Value := Option GoString)
        (Outcome := DocResult) retries _
  | _ =>
    exact Snapshot.lower_respond (Key := SnapKey) (Value := Option GoString)
      (Outcome := DocResult) retries _

end lower

end Wandler.DocsSnap
