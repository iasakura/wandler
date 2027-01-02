/-
The document application with its data in a database: how a database holds a state of the model of
`Wandler/Examples/Docs.lean`. The server of examples/docssnap keeps its data so. That of examples/docsdb has the same
tables for its documents, but the accounts of package account (`Wandler/Examples/DocsDbStores.lean`).

The model is that of examples/docs, unchanged, so its theorems hold for this application too.
What is new is `Stores settings store state`: the tables of the database `store` say what the
state `state` of the model says. It holds when the server starts, of the database as it is then
and the state that the model starts in, and every transaction of the server keeps it. Every
database holds a state (`stateOf`, `stores_stateOf`), so the server needs nothing of the database
that it starts with.

    passwords      NAME     the password of the user NAME
    contents       DOC      the content of the document DOC
    readers/DOC    NAME     anything, if the user NAME may read DOC
    sessions       TOKEN    a byte and the name of the user, or nothing after a logout
-/
module

public import Wandler.Examples.Docs
public import Wandler.Kv.Impl

@[expose] public section

noncomputable section

namespace Wandler.Docs

open Perennial

/-- What the table `sessions` says of a token, from what it has for the token. -/
def sessionStatus : Option Bytes → TokenStatus
  | none => .unused
  | some [] => .revoked
  | some (_ :: user) => .valid user

/-- The database `store` holds the state `state` of the model with the settings `settings`. -/
structure Stores (settings : DocSettings) (store : KvStore) (state : DocState) : Prop where
  password (user : UserName) : settings.passwordOf user = store !! (ascii "passwords", user)
  content (doc : DocName) : state.content doc = (store !! (ascii "contents", doc)).getD []
  reader (doc : DocName) (user : UserName) :
    user ∈ state.readersOf doc ↔ (store !! (ascii "readers/" ++ doc, user)).isSome
  token (token : Token) :
    state.tokenStatus token = sessionStatus (store !! (ascii "sessions", token))

/-! ## The tables are apart -/

theorem ne_of_head {a b : Bytes} (h : a.head? ≠ b.head?) : a ≠ b := fun e => h (e ▸ rfl)

theorem readers_ne_passwords (doc : DocName) : ascii "readers/" ++ doc ≠ ascii "passwords" :=
  ne_of_head (by simp [ascii])

theorem readers_ne_contents (doc : DocName) : ascii "readers/" ++ doc ≠ ascii "contents" :=
  ne_of_head (by simp [ascii])

theorem readers_ne_sessions (doc : DocName) : ascii "readers/" ++ doc ≠ ascii "sessions" :=
  ne_of_head (by simp [ascii])

/-! ## What the transactions of the server do to the state -/

section stores
variable {settings : DocSettings} {store : KvStore} {state : DocState}

/-- A user with a valid session whom the table of the document names may read it. -/
theorem Stores.mayRead (stores : Stores settings store state) {token : Token} {doc : DocName}
    {first : Byte} {user : UserName}
    (session : store !! (ascii "sessions", token) = some (first :: user))
    (reader : (store !! (ascii "readers/" ++ doc, user)).isSome) : MayRead state token doc :=
  ⟨user, by rw [stores.token, session]; rfl, (stores.reader doc user).2 reader⟩

/-- Writing a session: a login or a logout. -/
theorem Stores.setSession (stores : Stores settings store state) (token : Token) (value : Bytes) :
    Stores settings (<[(ascii "sessions", token) := value]> store)
      { state with tokens := state.tokens.insert token (sessionStatus (some value)) } where
  password user := by
    rw [GMap.lookup_insert_ne _ _ (fun h => by cases h)]; exact stores.password user
  content doc := by
    rw [GMap.lookup_insert_ne _ _ (fun h => by cases h)]; exact stores.content doc
  reader doc user := by
    rw [GMap.lookup_insert_ne _ _ (fun h => readers_ne_sessions doc (congrArg Prod.fst h).symm)]
    exact stores.reader doc user
  token other := by
    rw [DocState.tokenStatus_insert, GMap.lookup_insert_eq_iff]
    by_cases same : token = other
    · subst same; simp
    · rw [ite_eq_right same, ite_eq_right (fun h => same (congrArg Prod.snd h))]
      exact stores.token other

/-- Writing the readers of one document. -/
theorem Stores.setReaders (stores : Stores settings store state) (doc : DocName)
    (users : List UserName) {store' : KvStore}
    (others : ∀ key : KvKey, key.1 ≠ ascii "readers/" ++ doc → store' !! key = store !! key)
    (these : ∀ user : UserName, user ∈ users ↔ (store' !! (ascii "readers/" ++ doc, user)).isSome) :
    Stores settings store' { state with readers := state.readers.insert doc users } where
  password user := by
    rw [others _ (readers_ne_passwords doc).symm]; exact stores.password user
  content other := by
    rw [others _ (readers_ne_contents doc).symm]; exact stores.content other
  token token := by
    rw [others _ (readers_ne_sessions doc).symm]; exact stores.token token
  reader other user := by
    unfold DocState.readersOf
    rw [GMap.lookup_insert_eq_iff]
    by_cases same : doc = other
    · subst same; rw [ite_eq_left rfl]; exact these user
    · rw [ite_eq_right same, others _ (fun h => same (List.append_cancel_left h).symm)]
      exact stores.reader other user

theorem Stores.share (stores : Stores settings store state) (doc : DocName) (user : UserName)
    (value : Bytes) :
    Stores settings (<[(ascii "readers/" ++ doc, user) := value]> store)
      { state with readers := state.readers.insert doc (user :: state.readersOf doc) } := by
  refine stores.setReaders doc _ (fun key ne => ?_) fun other => ?_
  · exact GMap.lookup_insert_ne _ _ (fun h => ne (congrArg Prod.fst h).symm)
  · rw [GMap.lookup_insert_eq_iff, List.mem_cons]
    by_cases same : user = other
    · subst same; simp
    · rw [ite_eq_right (fun h => same (congrArg Prod.snd h)), ← stores.reader doc other]
      exact ⟨fun h => h.resolve_left (fun e => same e.symm), .inr⟩

theorem Stores.unshare (stores : Stores settings store state) (doc : DocName) (user : UserName) :
    Stores settings (store.delete (ascii "readers/" ++ doc, user))
      { state with readers :=
          state.readers.insert doc ((state.readersOf doc).filter (· ≠ user)) } := by
  refine stores.setReaders doc _ (fun key ne => ?_) fun other => ?_
  · exact GMap.lookup_delete_ne _ (fun h => ne (congrArg Prod.fst h).symm)
  · rw [GMap.lookup_delete_iff, List.mem_filter]
    by_cases same : user = other
    · subst same; simp
    · rw [ite_eq_right (fun h => same (congrArg Prod.snd h)), ← stores.reader doc other]
      exact ⟨fun h => h.1, fun h => ⟨h, by simpa using fun e => same e.symm⟩⟩

end stores

/-! ## The model of a database

Whatever a database holds, it holds some state of the model: `stateOf store`. So a server that
starts with the database `store` follows the model with the settings `settingsOf store`. -/

/-- The users whom the table of `doc` names. -/
def readersIn (store : KvStore) (doc : DocName) : List UserName :=
  store.domList.filterMap fun key => if key.1 = ascii "readers/" ++ doc then some key.2 else none

theorem mem_readersIn (store : KvStore) (doc : DocName) (user : UserName) :
    user ∈ readersIn store doc ↔ (store !! (ascii "readers/" ++ doc, user)).isSome := by
  unfold readersIn
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨table, key⟩, isKey, h⟩
    split at h
    · next eq =>
      cases h
      rw [← GMap.mem_dom_list]
      exact (show table = ascii "readers/" ++ doc from eq) ▸ isKey
    · cases h
  · intro h
    exact ⟨_, (GMap.mem_dom_list _ _).2 h, by simp⟩

/-- The state of the model that the database `store` holds. -/
def stateOf (store : KvStore) : DocState where
  tokens :=
    ⟨fun token => (store !! (ascii "sessions", token)).map fun value => sessionStatus (some value),
      store.domList.map Prod.snd, fun token h => List.mem_map.2 ⟨(ascii "sessions", token),
        (GMap.mem_dom_list _ _).2 (by simpa using h), rfl⟩⟩
  readers :=
    ⟨fun doc => if readersIn store doc = [] then none else some (readersIn store doc),
      store.domList.map (fun key => key.1.drop 8), fun doc h => by
        have some : readersIn store doc ≠ [] := fun empty => by simp [empty] at h
        obtain ⟨user, isReader⟩ := List.exists_mem_of_ne_nil _ some
        exact List.mem_map.2 ⟨(ascii "readers/" ++ doc, user),
          (GMap.mem_dom_list _ _).2 ((mem_readersIn store doc user).1 isReader), rfl⟩⟩
  contents :=
    ⟨fun doc => store !! (ascii "contents", doc),
      store.domList.map Prod.snd, fun doc h => List.mem_map.2 ⟨(ascii "contents", doc),
        (GMap.mem_dom_list _ _).2 h, rfl⟩⟩

/-- The settings of the model for a server that starts with the database `store`: the passwords
are those of the table `passwords`, and the model starts in the state that `store` holds. -/
def settingsOf (store : KvStore) : DocSettings where
  passwordOf user := store !! (ascii "passwords", user)
  loginOf := loginOf
  tokenOf := tokenOf
  initial := stateOf store

theorem stores_stateOf (store : KvStore) : Stores (settingsOf store) store (stateOf store) where
  password _ := rfl
  content _ := rfl
  reader doc user := by
    have same : (stateOf store).readersOf doc = readersIn store doc := by
      show (if readersIn store doc = [] then none else some (readersIn store doc)).getD [] = _
      split
      · next empty => rw [empty]; rfl
      · rfl
    rw [same]; exact mem_readersIn store doc user
  token token := by
    show ((store !! (ascii "sessions", token)).map fun value => sessionStatus (some value)).getD
      .unused = _
    cases store !! (ascii "sessions", token) <;> rfl

end Wandler.Docs
