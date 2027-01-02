/-
How a database holds a state of examples/docsdb (`Wandler/Examples/DocsDbModel.lean`), and what its transactions do.

    contents       DOC      the content of the document DOC
    readers/DOC    NAME     anything, if the user NAME may read DOC

and the tables of the accounts (`Wandler/Account/Stores.lean`). Every database holds some state (`stateOf`,
`stores_stateOf`), so the server needs nothing of the database that it starts with.
-/
module

public import Wandler.Examples.DocsDb
public import Wandler.Examples.DocsDbModel

@[expose] public section

noncomputable section

namespace Wandler.DocsDb

open Perennial
open Account (UserName Token Seconds)

/-- The database `store` holds the state `state`. -/
structure Stores (store : KvStore) (state : State) : Prop where
  accounts : Account.Stores store state.accounts
  content (doc : DocName) : state.content doc = (store !! (ascii "contents", doc)).getD []
  reader (doc : DocName) (user : UserName) :
    user ∈ state.readersOf doc ↔ (store !! (ascii "readers/" ++ doc, user)).isSome

/-- The state that the database `store` holds. -/
def stateOf (store : KvStore) : State where
  accounts := Account.accountsOf store
  readers := (Docs.stateOf store).readers
  contents := (Docs.stateOf store).contents

theorem stores_stateOf (store : KvStore) : Stores store (stateOf store) where
  accounts := Account.stores_accountsOf store
  content := (Docs.stores_stateOf store).content
  reader := (Docs.stores_stateOf store).reader

/-- A database without rows in the table `sessions` has no sessions. -/
theorem noSessions_stateOf {store : KvStore} (none : ∀ digest : Account.Text, store !! (ascii "sessions", digest) = none)
    (digest : Account.Text) : (stateOf store).accounts.sessions !! digest = .none := by
  rw [(stores_stateOf store).accounts.session, none]; rfl

/-! ## The tables are apart -/

theorem readers_other (doc : DocName) : ascii "readers/" ++ doc ∉ Account.tables := by
  simp [Account.tables, ascii]

theorem contents_other : ascii "contents" ∉ Account.tables := by decide

/-! ## What the transactions do to the state -/

variable {store : KvStore} {state : State}

/-- Writing the readers of one document. -/
theorem Stores.setReaders (stores : Stores store state) (doc : DocName) (users : List UserName) {store' : KvStore}
    (others : ∀ key : KvKey, key.1 ≠ ascii "readers/" ++ doc → store' !! key = store !! key)
    (these : ∀ user : UserName, user ∈ users ↔ (store' !! (ascii "readers/" ++ doc, user)).isSome) :
    Stores store' { state with readers := <[doc := users]> state.readers } where
  accounts := stores.accounts.congr fun key mem => others key fun same => readers_other doc (same ▸ mem)
  content other := by rw [others _ (Docs.readers_ne_contents doc).symm]; exact stores.content other
  reader other user := by
    unfold State.readersOf
    rw [GMap.lookup_insert_eq_iff]
    by_cases same : doc = other
    · subst same; rw [ite_eq_left rfl]; exact these user
    · rw [ite_eq_right same, others _ (fun h => same (List.append_cancel_left h).symm)]
      exact stores.reader other user

theorem Stores.share (stores : Stores store state) (doc : DocName) (user : UserName) (value : Bytes) :
    Stores (<[(ascii "readers/" ++ doc, user) := value]> store)
      { state with readers := <[doc := user :: state.readersOf doc]> state.readers } := by
  refine stores.setReaders doc _ (fun key ne => ?_) fun other => ?_
  · exact GMap.lookup_insert_ne _ _ (fun h => ne (congrArg Prod.fst h).symm)
  · rw [GMap.lookup_insert_eq_iff, List.mem_cons]
    by_cases same : user = other
    · subst same; simp
    · rw [ite_eq_right (fun h => same (congrArg Prod.snd h)), ← stores.reader doc other]
      exact ⟨fun h => h.resolve_left (fun e => same e.symm), .inr⟩

theorem Stores.unshare (stores : Stores store state) (doc : DocName) (user : UserName) :
    Stores (store.delete (ascii "readers/" ++ doc, user))
      { state with readers := <[doc := (state.readersOf doc).filter (· ≠ user)]> state.readers } := by
  refine stores.setReaders doc _ (fun key ne => ?_) fun other => ?_
  · exact GMap.lookup_delete_ne _ (fun h => ne (congrArg Prod.fst h).symm)
  · rw [GMap.lookup_delete_iff, List.mem_filter]
    by_cases same : user = other
    · subst same; simp
    · rw [ite_eq_right (fun h => same (congrArg Prod.snd h)), ← stores.reader doc other]
      exact ⟨fun h => h.1, fun h => ⟨h, by simpa using fun e => same e.symm⟩⟩

section commits
variable {isSecure : Bool} {lifetime : Nat} {initial : State}

/-- If the database commits `txn`, the application takes `action` with the result `result`. -/
abbrev Commits (isSecure : Bool) (lifetime : Nat) (initial : State) (txn : KvTxn) (action : Action)
    (result : Result) : Prop :=
  (app isSecure lifetime initial).Commits Stores txn action result

/-- The accounts after a transaction that writes only to their tables. -/
theorem Stores.setAccounts (stores : Stores store state) {txn : KvTxn} {after : Account.State}
    (stored : Account.Stores (txn.apply store) after) (only : ∀ write ∈ txn.writes, write.1.1 ∈ Account.tables) :
    Stores (txn.apply store) { state with accounts := after } where
  accounts := stored
  content doc := by rw [Account.apply_others only contents_other]; exact stores.content doc
  reader doc user := by rw [Account.apply_others only (readers_other doc)]; exact stores.reader doc user

/-- The transactions of package account do here what they do to the accounts. -/
theorem commits_account {txn : KvTxn} {did : Account.Action} {got : Account.Result}
    (commits : Account.Commits lifetime txn did got) :
    Commits isSecure lifetime initial txn (.account did) (.account got) := by
  intro store state stores current
  obtain ⟨after, stored, step | ⟨rfl, expires⟩⟩ := commits.steps stores.accounts current
  · exact ⟨_, .account step, stores.setAccounts stored commits.others⟩
  · exact ⟨_, .expired expires, stores.setAccounts stored commits.others⟩

/-- The transaction `txn` has found out whether the user who has the session `token` may read `doc`. -/
structure FindsReader (txn : KvTxn) (token : Token) (now : Seconds) (doc : DocName) (isReader : Bool) : Prop where
  may : ∀ {store : KvStore} {state : State}, Stores store state → txn.Current store →
    (state.MayRead token now doc ↔ isReader = true)
  writes : isReader = true → txn.writes = []
  refuses : isReader = false → ∀ {store : KvStore} {state : State}, Stores store state → txn.Current store →
    ∃ after : Account.State, Stores (txn.apply store) { state with accounts := after } ∧
      (after = state.accounts ∨ Account.Expires state.accounts after)

/-- Nobody has the session. -/
theorem findsReader_none {txn : KvTxn} {token : Token} {now : Seconds}
    (finds : Account.FindsUser {} txn token now none) (doc : DocName) : FindsReader txn token now doc false where
  may stores current := by
    refine ⟨fun ⟨_, isUser, _⟩ => ?_, nofun⟩
    rw [finds.isUser stores.accounts current] at isUser; cases isUser
  writes := nofun
  refuses _ _ _ stores current := by
    obtain ⟨-, after, stored, change⟩ := finds.refuses.1 stores.accounts current
    exact ⟨after, stores.setAccounts stored finds.refuses.2, change⟩

/-- `user` has the session, and the table of the document says whether they may read it. -/
theorem findsReader_some {txn : KvTxn} {token : Token} {now : Seconds} {user : UserName}
    (finds : Account.FindsUser {} txn token now (some user)) (doc : DocName) (seen : Option (Option GoString)) :
    FindsReader (txn.read (ascii "readers/" ++ doc, user) seen) token now doc seen.join.isSome where
  may {store state} stores current := by
    obtain ⟨earlier, rfl⟩ := (KvTxn.current_read ..).1 current
    have isUser := finds.isUser stores.accounts earlier
    show _ ↔ (store !! (ascii "readers/" ++ doc, user)).isSome = true
    rw [← stores.reader]
    exact ⟨fun ⟨_, isOther, reader⟩ => by cases isUser.symm.trans isOther; exact reader,
      fun reader => ⟨user, isUser, reader⟩⟩
  writes _ := finds.writes_of_some
  refuses _ {store state} stores _ := by
    refine ⟨state.accounts, ?_, .inl rfl⟩
    rw [KvTxn.apply_read, KvTxn.apply_of_writes_nil finds.writes_of_some]
    exact stores

section reader
variable {txn : KvTxn} {token : Token} {now : Seconds} {doc : DocName}

theorem FindsReader.commits_denied (finds : FindsReader txn token now doc false) {action : Action}
    (isOn : action.IsOn token doc) : Commits isSecure lifetime initial txn action .denied := by
  intro store state stores current
  obtain ⟨after, stored, rfl | expires⟩ := finds.refuses rfl stores current
  · exact ⟨_, .denied isOn fun may => Bool.false_ne_true ((finds.may stores current).1 may), stored⟩
  · refine ⟨_, ?_, stored⟩
    have refusal : action.refusal = .denied := by rcases isOn with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    exact refusal ▸ .expired expires

theorem FindsReader.commits_read (finds : FindsReader txn token now doc true) (seen : Option (Option GoString)) :
    Commits isSecure lifetime initial (txn.read (ascii "contents", doc) seen) (.read token doc)
      (.content (seen.join.getD [])) := by
  intro store state stores current
  obtain ⟨earlier, rfl⟩ := (KvTxn.current_read ..).1 current
  refine ⟨state, ?_, ?_⟩
  · rw [show (some (store !! (ascii "contents", doc))).join.getD [] = state.content doc from (stores.content doc).symm]
    exact .read ((finds.may stores earlier).2 rfl)
  · rw [KvTxn.apply_read, KvTxn.apply_of_writes_nil (finds.writes rfl)]; exact stores

theorem FindsReader.commits_share (finds : FindsReader txn token now doc true) (user : UserName) :
    Commits isSecure lifetime initial (txn.write (ascii "readers/" ++ doc, user) (some [])) (.share token doc user)
      .shared := by
  intro store state stores current
  refine ⟨_, .share ((finds.may stores current).2 rfl), ?_⟩
  rw [KvTxn.apply_put, KvTxn.apply_of_writes_nil (finds.writes rfl)]
  exact stores.share doc user _

theorem FindsReader.commits_unshare (finds : FindsReader txn token now doc true) (user : UserName) :
    Commits isSecure lifetime initial (txn.write (ascii "readers/" ++ doc, user) none) (.unshare token doc user)
      .unshared := by
  intro store state stores current
  refine ⟨_, .unshare ((finds.may stores current).2 rfl), ?_⟩
  rw [KvTxn.apply_delete, KvTxn.apply_of_writes_nil (finds.writes rfl)]
  exact stores.unshare doc user

end reader

end commits

end Wandler.DocsDb
