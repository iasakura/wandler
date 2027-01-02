/-
How a database holds accounts (`Wandler/Account/Model.lean`), and what the transactions of package `account` do to them.

    passwords      NAME     a text that the password of the user NAME fits
    generations    NAME     how many times NAME has ended all sessions or changed the password, or nothing
    sessions       DIGEST   "ENDS GENERATION NAME", or "" if the session has ended
    failures       NAME     how many wrong passwords came for NAME lately. It is no part of the accounts

`Stores store state` says that the database `store` holds the accounts `state`. Every database holds some
(`stores_accountsOf`): a row of `sessions` that does not have this form is an ended session. So nothing is asked of the
database with which a program starts.

`Stores` depends only on these tables (`Stores.congr`), and the transactions write only to them
(`Commits.others`). So an application can have other tables, about which it says what it likes.
-/
module

public import Wandler.Account.Model
public import Wandler.Http.Cut
public import Wandler.Http.Input
public import Wandler.Kv.App

@[expose] public section

noncomputable section

namespace Wandler.Account

open Perennial

/-! ## The tables -/

def tables : List Bytes := [ascii "passwords", ascii "generations", ascii "sessions", ascii "failures"]

/-- The number that a text is, or 0 if it is none that a program can have. -/
def numberOf (text : Bytes) : Nat := (text.toNat?.filter (· < 2 ^ 64)).getD 0

/-- `ENDS GENERATION NAME` -/
def sessionRow (ends : Seconds) (generation : Nat) (user : UserName) : Bytes :=
  Bytes.ofNat ends ++ ascii " " ++ Bytes.ofNat generation ++ ascii " " ++ user

/-- The session that a row describes. -/
def sessionOf (row : Bytes) : Session :=
  match cutByte Byte.space row with
  | some (ends, rest) =>
    match cutByte Byte.space rest with
    | some (generation, user) => .of user (numberOf ends) (numberOf generation)
    | none => .ended
  | none => .ended

/-- The database `store` holds the accounts `state`. -/
structure Stores (store : KvStore) (state : State) : Prop where
  text (user : UserName) : state.texts !! user = store !! (ascii "passwords", user)
  generation (user : UserName) :
    state.generation user = numberOf ((store !! (ascii "generations", user)).getD [])
  session (digest : Digest) :
    state.sessions !! digest = (store !! (ascii "sessions", digest)).map sessionOf

/-! ## What one write does -/

theorem numberOf_lt (text : Bytes) : numberOf text < 2 ^ 64 := by
  unfold numberOf
  cases h : text.toNat?.filter (· < 2 ^ 64) with
  | none => decide
  | some n => simpa using (Option.filter_eq_some_iff.1 h).2

theorem numberOf_ofNat {n : Nat} (fits : n < 2 ^ 64) : numberOf (Bytes.ofNat n) = n := by
  unfold numberOf
  rw [Bytes.toNat?_ofNat]
  simp [Option.filter, fits]

theorem sessionOf_row {ends : Seconds} {generation : Nat} (user : UserName) (endsFits : ends < 2 ^ 64)
    (generationFits : generation < 2 ^ 64) :
    sessionOf (sessionRow ends generation user) = .of user ends generation := by
  unfold sessionOf sessionRow
  rw [show Bytes.ofNat ends ++ ascii " " ++ Bytes.ofNat generation ++ ascii " " ++ user =
    Bytes.ofNat ends ++ Byte.space :: (Bytes.ofNat generation ++ Byte.space :: user) by
      simp [ascii, Byte.space, List.append_assoc]]
  rw [cutByte_append (Bytes.ofNat_no_space _)]
  dsimp only
  rw [cutByte_append (Bytes.ofNat_no_space _)]
  dsimp only
  rw [numberOf_ofNat endsFits, numberOf_ofNat generationFits]

variable {store : KvStore} {state : State}

/-- Two databases with the same rows in these tables hold the same accounts. -/
theorem Stores.congr (stores : Stores store state) {store' : KvStore}
    (same : ∀ key : KvKey, key.1 ∈ tables → store' !! key = store !! key) : Stores store' state where
  text user := by rw [same _ (by simp [tables])]; exact stores.text user
  generation user := by rw [same _ (by simp [tables])]; exact stores.generation user
  session digest := by rw [same _ (by simp [tables])]; exact stores.session digest

theorem Stores.setText (stores : Stores store state) (user : UserName) (text : Text) :
    Stores (<[(ascii "passwords", user) := text]> store) { state with texts := <[user := text]> state.texts } where
  text other := by
    rw [GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff]
    by_cases same : user = other
    · subst same; simp
    · rw [ite_eq_right same, ite_eq_right (fun h => same (congrArg Prod.snd h))]; exact stores.text other
  generation other := by rw [GMap.lookup_insert_ne _ _ (by simp [ascii])]; exact stores.generation other
  session digest := by rw [GMap.lookup_insert_ne _ _ (by simp [ascii])]; exact stores.session digest

theorem Stores.setGeneration (stores : Stores store state) (user : UserName) {generation : Nat}
    (fits : generation < 2 ^ 64) :
    Stores (<[(ascii "generations", user) := Bytes.ofNat generation]> store)
      { state with generations := <[user := generation]> state.generations } where
  text other := by rw [GMap.lookup_insert_ne _ _ (by simp [ascii])]; exact stores.text other
  generation other := by
    unfold State.generation
    dsimp only
    rw [GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff]
    by_cases same : user = other
    · subst same; simp [numberOf_ofNat fits]
    · rw [ite_eq_right same, ite_eq_right (fun h => same (congrArg Prod.snd h))]; exact stores.generation other
  session digest := by rw [GMap.lookup_insert_ne _ _ (by simp [ascii])]; exact stores.session digest

theorem Stores.setSession (stores : Stores store state) (digest : Digest) {row : Bytes} {session : Session}
    (isRow : sessionOf row = session) :
    Stores (<[(ascii "sessions", digest) := row]> store)
      { state with sessions := <[digest := session]> state.sessions } where
  text other := by rw [GMap.lookup_insert_ne _ _ (by simp [ascii])]; exact stores.text other
  generation other := by rw [GMap.lookup_insert_ne _ _ (by simp [ascii])]; exact stores.generation other
  session other := by
    rw [GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff]
    by_cases same : digest = other
    · subst same; simp [isRow]
    · rw [ite_eq_right same, ite_eq_right (fun h => same (congrArg Prod.snd h))]; exact stores.session other

/-- The count of wrong passwords is no part of the accounts. -/
theorem Stores.setFailures (stores : Stores store state) (user : UserName) (row : Bytes) :
    Stores (<[(ascii "failures", user) := row]> store) state where
  text other := by rw [GMap.lookup_insert_ne _ _ (by simp [ascii])]; exact stores.text other
  generation other := by rw [GMap.lookup_insert_ne _ _ (by simp [ascii])]; exact stores.generation other
  session digest := by rw [GMap.lookup_insert_ne _ _ (by simp [ascii])]; exact stores.session digest

/-! ## The accounts of any database -/

/-- The rows of one table, each changed by `read`. -/
def tableOf {Value : Type} (store : KvStore) (table : Bytes) (read : Bytes → Value) : GMap Bytes Value :=
  ⟨fun key => (store !! (table, key)).map read, store.domList.map Prod.snd, fun key h =>
    List.mem_map.2 ⟨(table, key), (GMap.mem_dom_list _ _).2 (by simpa using h), rfl⟩⟩

theorem tableOf_lookup {Value : Type} (store : KvStore) (table : Bytes) (read : Bytes → Value) (key : Bytes) :
    tableOf store table read !! key = (store !! (table, key)).map read := rfl

/-- The accounts that the database `store` holds. -/
def accountsOf (store : KvStore) : State where
  texts := tableOf store (ascii "passwords") id
  generations := tableOf store (ascii "generations") numberOf
  sessions := tableOf store (ascii "sessions") sessionOf

theorem stores_accountsOf (store : KvStore) : Stores store (accountsOf store) where
  text user := by unfold accountsOf; dsimp only; rw [tableOf_lookup, Option.map_id]; rfl
  generation user := by
    unfold accountsOf State.generation
    dsimp only
    rw [tableOf_lookup]
    cases store !! (ascii "generations", user) <;> rfl
  session _ := rfl

/-! ## What the transactions do -/

/-- If the database commits `txn`, the accounts take `action` with the result `result`, or they refuse it because a
session is over, which then ends. Nothing else is written. -/
structure Commits (lifetime : Nat) (txn : KvTxn) (action : Action) (result : Result) : Prop where
  steps : ∀ {store : KvStore} {state : State}, Stores store state → txn.Current store → ∃ after : State,
    Stores (txn.apply store) after ∧
      (Step lifetime state action result after ∨ result = .refused ∧ Expires state after)
  others : ∀ write ∈ txn.writes, write.1.1 ∈ tables

/-- A transaction that writes only to the tables of the accounts leaves the others as they are. -/
theorem apply_others {txn : KvTxn} (only : ∀ write ∈ txn.writes, write.1.1 ∈ tables) {key : KvKey}
    (other : key.1 ∉ tables) (store : KvStore) : txn.apply store !! key = store !! key := by
  unfold KvTxn.apply
  generalize txn.writes = writes at only
  induction writes generalizing store with
  | nil => rfl
  | cons write writes ih =>
    have apart : write.1 ≠ key := fun same => other (same ▸ only write List.mem_cons_self)
    rw [List.foldl_cons, ih _ fun write mem => only write (List.mem_cons_of_mem _ mem)]
    unfold KvTxn.applyWrite
    split
    · exact GMap.lookup_insert_ne _ _ apart
    · exact GMap.lookup_delete_ne _ apart

/-- The transaction `after` has read, after what `before` has, who has the session `token` at the time `now`. If the
session is over, it ends it. Otherwise it writes nothing. -/
structure FindsUser (before after : KvTxn) (token : Token) (now : Seconds) (found : Option UserName) : Prop where
  current : ∀ {store : KvStore}, after.Current store → before.Current store
  isUser : ∀ {store : KvStore} {state : State}, Stores store state → after.Current store →
    state.userAt token now = found
  writes : after.writes = before.writes ∨ found = none ∧
    after.writes = before.writes ++ [((ascii "sessions", Secret.digest token), some [])] ∧
    ∀ {store : KvStore} {state : State}, Stores store state → after.Current store →
      ∃ (user : UserName) (ends : Seconds) (generation : Nat), ends ≤ now ∧
        state.sessions !! Secret.digest token = some (.of user ends generation)

theorem FindsUser.writes_of_some {before after : KvTxn} {token : Token} {now : Seconds} {user : UserName}
    (finds : FindsUser before after token now (some user)) : after.writes = before.writes :=
  finds.writes.resolve_right nofun

/-- A transaction that only finds out that there is no user leaves the accounts as they are, or ends a session that is
over. It writes nothing else. -/
theorem FindsUser.refuses {txn : KvTxn} {token : Token} {now : Seconds} (finds : FindsUser {} txn token now none) :
    (∀ {store : KvStore} {state : State}, Stores store state → txn.Current store → state.userAt token now = none ∧
      ∃ after : State, Stores (txn.apply store) after ∧ (after = state ∨ Expires state after)) ∧
    ∀ write ∈ txn.writes, write.1.1 ∈ tables := by
  rcases finds.writes with writes | ⟨_, writes, over⟩
  · refine ⟨fun {store state} stores current => ⟨finds.isUser stores current, state, ?_, .inl rfl⟩, ?_⟩
    · rw [KvTxn.apply_of_writes_nil writes]; exact stores
    · rw [writes]; nofun
  · refine ⟨fun {store state} stores current => ⟨finds.isUser stores current, ?_⟩, ?_⟩
    · obtain ⟨user, ends, generation, isOver, session⟩ := over stores current
      refine ⟨_, ?_, .inr (.ends session isOver)⟩
      unfold KvTxn.apply
      rw [writes]
      exact stores.setSession _ rfl
    · rw [writes]; simp [tables]

section commits
variable {lifetime : Nat} {user : UserName} {password : Password} {text : Text} {token : Token} {now : Seconds}

theorem commits_taken {seen : Option (Option GoString)} (isTaken : seen.join.isSome) :
    Commits lifetime (({} : KvTxn).read (ascii "passwords", user) seen) (.register user password) .taken where
  steps {store state} stores current := by
    simp only [KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
    subst current
    obtain ⟨text, has⟩ := Option.isSome_iff_exists.1 isTaken
    exact ⟨state, by simpa using stores, .inl (.taken ((stores.text user).trans has))⟩
  others := nofun

theorem commits_registered {seen : Option (Option GoString)} (isNew : seen.join = none)
    (fits : Secret.fits text password = true) :
    Commits lifetime ((({} : KvTxn).read (ascii "passwords", user) seen).write (ascii "passwords", user) (some text))
      (.register user password) .registered where
  steps {store state} stores current := by
    simp only [KvTxn.current_write, KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
    subst current
    refine ⟨_, ?_, .inl (.register ((stores.text user).trans isNew) fits)⟩
    rw [KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_empty]
    exact stores.setText user text
  others := by simp [KvTxn.write, KvTxn.read, tables]

/-- What a transaction finds out about a password that came for `user`, and that `isRight` if it fits `text`. -/
inductive Verdict where
  /-- It fits the text of the user. -/
  | right
  | wrong
  /-- Too many were wrong. -/
  | limited
  /-- The user has another text than `text`. -/
  | changed

/-- The transaction `txn` has found out the verdict. Unless the password is right, the action that came with it is
over. -/
def Judges (txn : KvTxn) (user : UserName) (text : Text) (isRight : Bool) : Verdict → Prop
  | .right => isRight = true ∧ ∃ seen failures : Option (Option GoString), seen.join = some text ∧
      txn = (({} : KvTxn).read (ascii "passwords", user) seen).read (ascii "failures", user) failures
  | .wrong => ∀ {lifetime : Nat} {action : Action} {password : Password}, action.Shows user password →
      isRight = Secret.fits text password → Commits lifetime txn action .refused
  | .limited => ∀ {lifetime : Nat} {action : Action} {password : Password}, action.Shows user password →
      Commits lifetime txn action .limited
  | .changed => True

theorem judges_nobody {seen : Option (Option GoString)} {isRight : Bool} (isNobody : seen.join = none) :
    Judges (({} : KvTxn).read (ascii "passwords", user) seen) user text isRight .wrong := fun shows _ =>
  { steps := fun {store state} stores current => by
      simp only [KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
      subst current
      refine ⟨state, by simpa using stores, .inl (.wrongPassword shows fun text has => ?_)⟩
      cases isNobody.symm.trans ((stores.text user).symm.trans has)
    others := nofun }

theorem judges_wrong {seen failures : Option (Option GoString)} {isRight : Bool} (here : seen.join = some text)
    (isWrong : isRight = false) (row : Bytes) :
    Judges (((({} : KvTxn).read (ascii "passwords", user) seen).read (ascii "failures", user) failures).write
      (ascii "failures", user) (some row)) user text isRight .wrong := fun shows isFit =>
  { steps := fun {store state} stores current => by
      simp only [KvTxn.current_write, KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
      obtain ⟨rfl, rfl⟩ := current
      refine ⟨state, ?_, .inl (.wrongPassword shows fun other has => ?_)⟩
      · rw [KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_read, KvTxn.apply_empty]
        exact stores.setFailures user row
      · cases here.symm.trans ((stores.text user).symm.trans has)
        exact isFit.symm.trans isWrong
    others := by simp [KvTxn.write, KvTxn.read, tables] }

theorem judges_limited {txn : KvTxn} {isRight : Bool} (writesNothing : txn.writes = []) :
    Judges txn user text isRight .limited := fun shows =>
  { steps := fun {store state} stores _ =>
      ⟨state, by rw [KvTxn.apply_of_writes_nil writesNothing]; exact stores, .inl (.limited shows)⟩
    others := by rw [writesNothing]; nofun }

theorem commits_issued {isToken : Secret.IsToken token} {seen failures used generation : Option (Option GoString)}
    (here : seen.join = some text)
    (fits : Secret.fits text password = true) (unused : used.join = none) (endsFits : now + lifetime < 2 ^ 64)
    (row : Bytes) (isRow : row = sessionRow (now + lifetime) (numberOf (generation.join.getD [])) user) :
    Commits lifetime (((((({} : KvTxn).read (ascii "passwords", user) seen).read (ascii "failures", user) failures).read
        (ascii "sessions", Secret.digest token) used).read (ascii "generations", user) generation).write
        (ascii "sessions", Secret.digest token) (some row))
      (.login user password) (.issued token isToken now) where
  steps {store state} stores current := by
    simp only [KvTxn.current_write, KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := current
    have number : numberOf ((some (store !! (ascii "generations", user))).join.getD []) = state.generation user :=
      (stores.generation user).symm
    refine ⟨_, ?_, .inl (.login ((stores.text user).trans here) fits ?_)⟩
    · rw [KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_read, KvTxn.apply_read, KvTxn.apply_read, KvTxn.apply_empty]
      refine stores.setSession _ ?_
      rw [isRow, number]
      exact sessionOf_row user endsFits (number ▸ numberOf_lt _)
    · rw [stores.session, show store !! (ascii "sessions", Secret.digest token) = none from unused]; rfl
  others := by simp [KvTxn.write, KvTxn.read, tables]

theorem commits_changed {next : Password} {nextText : Text} {seen failures generation : Option (Option GoString)}
    (here : seen.join = some text) (fits : Secret.fits text password = true)
    (fitsNext : Secret.fits nextText next = true) (small : numberOf (generation.join.getD []) + 1 < 2 ^ 64) :
    Commits lifetime (((((({} : KvTxn).read (ascii "passwords", user) seen).read (ascii "failures", user) failures).read
        (ascii "generations", user) generation).write (ascii "passwords", user) (some nextText)).write
        (ascii "generations", user) (some (Bytes.ofNat (numberOf (generation.join.getD []) + 1))))
      (.changePassword user password next) .changed where
  steps {store state} stores current := by
    simp only [KvTxn.current_write, KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := current
    have number : numberOf ((some (store !! (ascii "generations", user))).join.getD []) = state.generation user :=
      (stores.generation user).symm
    refine ⟨_, ?_, .inl (.changePassword ((stores.text user).trans here) fits fitsNext)⟩
    rw [KvTxn.apply_put, KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_read, KvTxn.apply_read, KvTxn.apply_empty]
    rw [number] at small ⊢
    exact (stores.setText user nextText).setGeneration user small
  others := by simp [KvTxn.write, KvTxn.read, tables]

theorem FindsUser.commits_refused {txn : KvTxn} {action : Action} (finds : FindsUser {} txn token now none)
    (uses : action = .logout token ∨ action = .logoutAll token) : Commits lifetime txn action .refused where
  steps stores current := by
    obtain ⟨none, after, stored, same | expires⟩ := finds.refuses.1 stores current
    · subst same; exact ⟨_, stored, .inl (.noSession uses none)⟩
    · exact ⟨_, stored, .inr ⟨rfl, expires⟩⟩
  others := finds.refuses.2

theorem FindsUser.commits_logout {txn : KvTxn} (finds : FindsUser {} txn token now (some user)) :
    Commits lifetime (txn.write (ascii "sessions", Secret.digest token) (some [])) (.logout token) .loggedOut where
  steps stores current := by
    refine ⟨_, ?_, .inl (.logout (finds.isUser stores current))⟩
    rw [KvTxn.apply_put, KvTxn.apply_of_writes_nil finds.writes_of_some]
    exact stores.setSession _ rfl
  others := by simp [KvTxn.write, finds.writes_of_some, tables]

theorem FindsUser.commits_logoutAll {txn : KvTxn} {seen : Option (Option GoString)}
    (finds : FindsUser {} txn token now (some user)) (fits : numberOf (seen.join.getD []) + 1 < 2 ^ 64) :
    Commits lifetime ((txn.read (ascii "generations", user) seen).write (ascii "generations", user)
        (some (Bytes.ofNat (numberOf (seen.join.getD []) + 1))))
      (.logoutAll token) .loggedOut where
  steps {store state} stores current := by
    simp only [KvTxn.current_write, KvTxn.current_read] at current
    obtain ⟨current, rfl⟩ := current
    have number : numberOf ((some (store !! (ascii "generations", user))).join.getD []) = state.generation user :=
      (stores.generation user).symm
    refine ⟨_, ?_, .inl (.logoutAll (finds.isUser stores current))⟩
    rw [KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_of_writes_nil finds.writes_of_some]
    rw [number] at fits ⊢
    exact stores.setGeneration user fits
  others := by simp [KvTxn.write, KvTxn.read, finds.writes_of_some, tables]

end commits

/-! ## What the reads of a session say -/

theorem findsUser_closed {before : KvTxn} {token : Token} {row : Option (Option GoString)}
    (closed : sessionOf (row.join.getD []) = .ended) (now : Seconds) :
    FindsUser before (before.read (ascii "sessions", Secret.digest token) row) token now none where
  current h := ((KvTxn.current_read ..).1 h).1
  isUser {store state} stores h := by
    obtain ⟨_, rfl⟩ := (KvTxn.current_read ..).1 h
    unfold State.userAt
    rw [stores.session]
    cases has : store !! (ascii "sessions", Secret.digest token) with
    | none => rfl
    | some text => rw [has] at closed; simp only [Option.map_some]; rw [show sessionOf text = .ended from closed]
  writes := .inl rfl

/-- A row that describes a session is there. -/
theorem row_isSome {row : Option (Option GoString)} {user : UserName} {ends : Seconds} {generation : Nat}
    (isOpen : sessionOf (row.join.getD []) = .of user ends generation) : row.join.map sessionOf =
      some (.of user ends generation) := by
  cases h : row.join with
  | none => rw [h] at isOpen; cases isOpen
  | some text => rw [h] at isOpen; exact congrArg some isOpen

theorem findsUser_over {before : KvTxn} {token : Token} {row : Option (Option GoString)} {user : UserName}
    {ends now : Seconds} {generation : Nat} (isOpen : sessionOf (row.join.getD []) = .of user ends generation)
    (over : ends ≤ now) :
    FindsUser before ((before.read (ascii "sessions", Secret.digest token) row).write
      (ascii "sessions", Secret.digest token) (some [])) token now none where
  current h := ((KvTxn.current_read ..).1 h).1
  isUser {store state} stores h := by
    obtain ⟨_, rfl⟩ := (KvTxn.current_read ..).1 ((KvTxn.current_write ..).1 h)
    unfold State.userAt
    rw [stores.session, show (store !! (ascii "sessions", Secret.digest token)).map sessionOf = _ from
      row_isSome isOpen]
    exact ite_eq_right fun good => absurd good.1 (Nat.not_lt.2 over)
  writes := .inr ⟨rfl, rfl, fun {store state} stores h => by
    obtain ⟨_, rfl⟩ := (KvTxn.current_read ..).1 ((KvTxn.current_write ..).1 h)
    exact ⟨user, ends, generation, over, (stores.session _).trans (row_isSome isOpen)⟩⟩

theorem findsUser_open {before : KvTxn} {token : Token} {row seen : Option (Option GoString)} {user : UserName}
    {ends now : Seconds} {generation : Nat} (isOpen : sessionOf (row.join.getD []) = .of user ends generation)
    (early : now < ends) :
    FindsUser before ((before.read (ascii "sessions", Secret.digest token) row).read (ascii "generations", user) seen)
      token now (if numberOf (seen.join.getD []) = generation then some user else none) where
  current h := ((KvTxn.current_read ..).1 ((KvTxn.current_read ..).1 h).1).1
  isUser {store state} stores h := by
    obtain ⟨earlier, rfl⟩ := (KvTxn.current_read ..).1 h
    obtain ⟨_, rfl⟩ := (KvTxn.current_read ..).1 earlier
    unfold State.userAt
    rw [stores.session, show (store !! (ascii "sessions", Secret.digest token)).map sessionOf = _ from
      row_isSome isOpen]
    dsimp only
    rw [stores.generation]
    by_cases same : numberOf ((store !! (ascii "generations", user)).getD []) = generation
    · rw [ite_eq_left ⟨early, same.symm⟩]; exact (ite_eq_left same).symm
    · rw [ite_eq_right fun good => same good.2.symm]; exact (ite_eq_right same).symm
  writes := .inl rfl

end Wandler.Account
