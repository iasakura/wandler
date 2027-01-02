/-
How a database holds a state of the board (`Wandler/Examples/Board.lean`), and what its transactions do.

    counters   posts   the number of posts that were ever written, if it is not 0
    posts      KEY     TIME LENGTH AUTHOR TEXT: a post that is not deleted. LENGTH is that of AUTHOR

and the tables of the accounts (`Wandler/Account/Stores.lean`). The key of the post with the number `n` is `postKey n`.
The database lists its keys in the order of their bytes, in which the newest post is the first one.

`Opens store` is what the program needs of the database when it first starts: all these tables are empty.
-/
module

public import Wandler.Account.Stores
public import Wandler.Examples.Board
public import Wandler.Http.Cut
public import Wandler.Kv.Impl
public import Wandler.Kv.Tables

@[expose] public section

noncomputable section

namespace Wandler.Board

open Perennial
open Account (UserName Token Seconds)

/-! ## The rows -/

/-- The key of a post, for a number up to `numbers`. -/
def postKey (number : Nat) : Bytes := numberKey (numbers - number)

/-- The value of a post in the database. -/
def postRow (post : Post) : Bytes :=
  Bytes.ofNat post.time ++ ascii " " ++ Bytes.ofNat post.author.length ++ ascii " " ++ post.author ++ post.text

inductive Table where
  | counters
  | posts

def Table.name : Table → Bytes
  | .counters => ascii "counters"
  | .posts => ascii "posts"

/-- The rows of each table, as pairs of a key and a value. -/
def rows (state : State) : Table → List KvRow
  | .counters => if state.written = 0 then [] else [(ascii "posts", Bytes.ofNat state.written)]
  | .posts => state.posts.map fun post => (postKey post.number, postRow post)

/-- What is so in every state that the application comes to. -/
structure Sound (state : State) : Prop where
  /-- The newest post is the first one. -/
  sorted : state.posts.Pairwise fun newer older => older.number < newer.number
  numbered : ∀ post ∈ state.posts, 1 ≤ post.number ∧ post.number ≤ state.written
  written : state.written < numbers
  /-- Go can write the numbers. -/
  fits : ∀ post ∈ state.posts, post.time < 2 ^ 64 ∧ post.author.length < 2 ^ 64

/-- Go can write the numbers of the post. -/
def Fits (post : Post) : Prop := post.number ≤ numbers ∧ post.time < 2 ^ 64 ∧ post.author.length < 2 ^ 64

theorem Sound.allFit {state : State} (sound : Sound state) {post : Post} (mem : post ∈ state.posts) : Fits post := by
  have := (sound.numbered post mem).2; have := sound.written
  exact ⟨by omega, sound.fits post mem⟩

/-- No two posts have one number. -/
theorem Sound.unique {state : State} (sound : Sound state) {post other : Post} (mem : post ∈ state.posts)
    (isOther : other ∈ state.posts) (same : post.number = other.number) : post = other := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem isOther
  rcases Nat.lt_trichotomy i j with less | rfl | more
  · have := List.pairwise_iff_getElem.1 sound.sorted i j hi hj less; omega
  · rfl
  · have := List.pairwise_iff_getElem.1 sound.sorted j i hj hi more; omega

/-- The database `store` holds the state `state`. -/
structure Stores (store : KvStore) (state : State) : Prop where
  accounts : Account.Stores store state.accounts
  sound : Sound state
  holds : store.Holds Table.name (rows state)

/-- The database `store` has no accounts and no posts. It may have other tables. -/
def Opens (store : KvStore) : Prop :=
  ∀ table ∈ Account.tables ++ [ascii "counters", ascii "posts"], ∀ key : Bytes, store !! (table, key) = none

/-! ## Facts about rows and keys -/

theorem Table.name_injective {table table' : Table} (same : table.name = table'.name) : table = table' := by
  cases table <;> cases table' <;> simp_all [Table.name, ascii]

theorem Table.other (table : Table) : table.name ∉ Account.tables := by cases table <;> decide

theorem Table.key_ne (table : Table) {own : Bytes} {key : KvKey} (mem : key.1 ∈ Account.tables) :
    (table.name, own) ≠ key := by
  rintro rfl; exact table.other mem

theorem postKey_injective {n m : Nat} (hn : n ≤ numbers) (hm : m ≤ numbers) (same : postKey n = postKey m) : n = m := by
  have := numberKey_injective same; omega

/-- What `Cut` finds in the value of a post. -/
theorem postRow_cut (post : Post) :
    cutByte Byte.space (postRow post) =
        some (Bytes.ofNat post.time, Bytes.ofNat post.author.length ++ ascii " " ++ (post.author ++ post.text)) ∧
      cutByte Byte.space (Bytes.ofNat post.author.length ++ ascii " " ++ (post.author ++ post.text)) =
        some (Bytes.ofNat post.author.length, post.author ++ post.text) := by
  constructor
  · unfold postRow
    simp only [List.append_assoc]
    exact cutByte_append (Bytes.ofNat_no_space _) _
  · simp only [List.append_assoc]
    exact cutByte_append (Bytes.ofNat_no_space _) _

theorem Opens.stores {store : KvStore} (opens : Opens store) : Stores store {} where
  accounts :=
    { text := fun user => by rw [opens _ (by decide)]; rfl
      generation := fun user => by rw [opens _ (by decide)]; rfl
      session := fun digest => by rw [opens _ (by decide)]; rfl }
  sound := ⟨.nil, nofun, by decide, nofun⟩
  holds table key value := by
    rw [opens _ (by cases table <;> decide)]; cases table <;> simp [rows]

section stores
variable {store : KvStore} {state : State}

/-- The number of the newest post, as the database has it. -/
theorem Stores.counted (stores : Stores store state) :
    store !! (ascii "counters", ascii "posts") = if state.written = 0 then none else some (Bytes.ofNat state.written) := by
  have row (value : Bytes) := stores.holds .counters (ascii "posts") value
  by_cases isNew : state.written = 0
  · rw [ite_eq_left isNew]
    refine Option.eq_none_iff_forall_ne_some.2 fun value same => ?_
    have := (row value).1 same
    simp [rows, isNew] at this
  · rw [ite_eq_right isNew]
    exact (row _).2 (by simp [rows, isNew])

theorem Stores.post_row (stores : Stores store state) {number : Nat} (small : number ≤ numbers) {value : Bytes} :
    store !! (ascii "posts", postKey number) = some value ↔
      ∃ post ∈ state.posts, post.number = number ∧ value = postRow post := by
  rw [show (ascii "posts") = Table.posts.name from rfl, stores.holds]
  simp only [rows, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨post, mem, isKey, rfl⟩
    have := (stores.sound.numbered post mem).2
    have := stores.sound.written
    exact ⟨post, mem, postKey_injective (by omega) small isKey, rfl⟩
  · rintro ⟨post, mem, rfl, rfl⟩; exact ⟨post, mem, rfl, rfl⟩

/-- A list of the table is a page of the board. -/
theorem Stores.page (stores : Stores store state) {before : Nat} (small : before ≤ numbers) {found : List KvRow}
    (isPage : store.IsPage ⟨ascii "posts", postKey before, pageSize⟩ found) :
    found = (state.page before).map fun post => (postKey post.number, postRow post) := by
  have bound : ∀ post ∈ state.posts, post.number ≤ numbers := fun post mem => by
    have := (stores.sound.numbered post mem).2; have := stores.sound.written; omega
  rw [stores.holds.page (table := .posts) (items := state.posts) (number := fun post => numbers - post.number)
    (row := postRow) (page := ⟨numbers - before, pageSize⟩) isPage rfl
    (stores.sound.sorted.imp_of_mem fun {a b} memA memB less => by
      have := bound a memA; have := bound b memB; omega)
    (fun _ _ => Nat.sub_le ..) (Nat.sub_le ..)]
  unfold Page.of State.page postKey
  congr 2
  refine List.filter_congr fun post mem => decide_eq_decide.2 ?_
  have := bound post mem
  show numbers - before < numbers - post.number ↔ _
  omega

/-! ## What the transactions do to the state -/

/-- The accounts after a transaction that writes only to their tables. -/
theorem Stores.setAccounts (stores : Stores store state) {txn : KvTxn} {after : Account.State}
    (stored : Account.Stores (txn.apply store) after) (only : ∀ write ∈ txn.writes, write.1.1 ∈ Account.tables) :
    Stores (txn.apply store) { state with accounts := after } where
  accounts := stored
  sound := ⟨stores.sound.sorted, stores.sound.numbered, stores.sound.written, stores.sound.fits⟩
  holds table key value := by rw [Account.apply_others only table.other]; exact stores.holds table key value

/-- A new post, and the number of posts with it. -/
theorem Stores.added (stores : Stores store state) {post : Post} (isNext : post.number = state.written + 1)
    (few : state.written + 1 < numbers) (fits : post.time < 2 ^ 64 ∧ post.author.length < 2 ^ 64) :
    Stores (<[(ascii "posts", postKey post.number) := postRow post]>
        (<[(ascii "counters", ascii "posts") := Bytes.ofNat (state.written + 1)]> store))
      { state with posts := post :: state.posts, written := state.written + 1 } where
  accounts := stores.accounts.congr fun key mem => by
    exact (GMap.lookup_insert_ne _ _ (Table.key_ne .posts mem)).trans
      (GMap.lookup_insert_ne _ _ (Table.key_ne .counters mem))
  sound :=
    { sorted := List.pairwise_cons.2 ⟨fun older mem => by
        have := (stores.sound.numbered older mem).2; omega, stores.sound.sorted⟩
      numbered := fun one mem => by
        rcases List.mem_cons.1 mem with rfl | mem
        · exact ⟨by omega, Nat.le_of_eq isNext⟩
        · have := stores.sound.numbered one mem; exact ⟨this.1, by show _ ≤ state.written + 1; omega⟩
      written := few
      fits := fun one mem => by
        rcases List.mem_cons.1 mem with rfl | mem
        · exact fits
        · exact stores.sound.fits one mem }
  holds table key value := by
    rw [show ascii "posts" = Table.posts.name from rfl, show ascii "counters" = Table.counters.name from rfl,
      KvStore.lookup_put Table.name_injective, KvStore.lookup_put Table.name_injective]
    have was := stores.holds table key value
    cases table with
    | counters =>
      simp only [reduceCtorEq, false_and, ↓reduceIte, true_and]
      refine KvStore.changed was ?_
      by_cases isCounter : Table.posts.name = key
      · subst isCounter; simp [rows, Table.name]
      · rw [ite_eq_right isCounter]
        have other : key ≠ ascii "posts" := fun same => isCounter same.symm
        by_cases isNew : state.written = 0 <;> simp [rows, isNew, other]
    | posts =>
      simp only [reduceCtorEq, false_and, ↓reduceIte, true_and]
      refine KvStore.added was (fun isHere before => ?_) ?_
      · obtain ⟨older, mem, same⟩ := List.mem_map.1 before
        have := (stores.sound.numbered older mem).2
        have := postKey_injective (by omega) (by omega) ((congrArg Prod.fst same).trans isHere.symm)
        omega
      · simp only [rows, List.map_cons, List.mem_cons, Prod.mk.injEq]
        rw [or_comm, eq_comm (a := key)]

/-- A post is deleted. -/
theorem Stores.removed (stores : Stores store state) {post : Post} (mem : post ∈ state.posts) :
    Stores (store.delete (ascii "posts", postKey post.number))
      { state with posts := state.posts.filter (· ≠ post) } where
  accounts := stores.accounts.congr fun key mem =>
    GMap.lookup_delete_ne _ (Table.key_ne .posts mem)
  sound :=
    { sorted := stores.sound.sorted.sublist List.filter_sublist
      numbered := fun one mem => stores.sound.numbered one (List.mem_filter.1 mem).1
      written := stores.sound.written
      fits := fun one mem => stores.sound.fits one (List.mem_filter.1 mem).1 }
  holds table key value := by
    rw [show ascii "posts" = Table.posts.name from rfl, KvStore.lookup_remove Table.name_injective]
    have was := stores.holds table key value
    cases table with
    | counters => simp only [reduceCtorEq, false_and, ↓reduceIte]; exact was
    | posts =>
      simp only [true_and]
      refine KvStore.removed was ?_
      simp only [rows, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨one, ⟨isOne, other⟩, rfl, rfl⟩
        refine ⟨⟨one, isOne, rfl, rfl⟩, fun same => other ?_⟩
        have small := stores.sound.written
        have := (stores.sound.numbered one isOne).2
        have := (stores.sound.numbered post mem).2
        exact stores.sound.unique isOne mem (postKey_injective (by omega) (by omega) same).symm
      · rintro ⟨⟨one, isOne, rfl, rfl⟩, other⟩
        exact ⟨one, ⟨isOne, fun same => other (same ▸ rfl)⟩, rfl, rfl⟩

end stores

section commits
variable {isSecure : Bool} {lifetime : Nat} {sheet : StaticFile} {txn : KvTxn} {token : Token} {now : Seconds}
  {user : UserName}

/-- If the database commits `txn`, the application takes `action` with the result `result`. -/
abbrev Commits (isSecure : Bool) (lifetime : Nat) (sheet : StaticFile) (txn : KvTxn) (action : Action)
    (result : Result) : Prop :=
  (app isSecure lifetime sheet).Commits Stores txn action result

/-- The transactions of package account do here what they do to the accounts. -/
theorem commits_account {did : Account.Action} {got : Account.Result} (commits : Account.Commits lifetime txn did got) :
    Commits isSecure lifetime sheet txn (.account did) (.account got) := by
  intro store state stores current
  obtain ⟨after, stored, step | ⟨rfl, expires⟩⟩ := commits.steps stores.accounts current
  · exact ⟨_, .account step, stores.setAccounts stored commits.others⟩
  · exact ⟨_, .expired expires, stores.setAccounts stored commits.others⟩

theorem commits_noSession (finds : Account.FindsUser {} txn token now none) {action : Action}
    (needs : (∃ text, action = .post token text) ∨ ∃ number, action = .delete token number) :
    Commits isSecure lifetime sheet txn action .noSession := by
  intro store state stores current
  obtain ⟨isNone, after, stored, rfl | expires⟩ := finds.refuses.1 stores.accounts current
  · exact ⟨_, .noSession needs isNone, stores.setAccounts stored finds.refuses.2⟩
  · refine ⟨_, ?_, stores.setAccounts stored finds.refuses.2⟩
    have refusal : action.refusal = .noSession := by rcases needs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    exact refusal ▸ .expired expires

/-- `last` is what the program takes for the number of posts, if it has read `value` for the counter. -/
def IsLast (last : Nat) (value : Option Bytes) : Prop :=
  match value with
  | none => last = 0
  | some digits => ∀ written < numbers, digits = Bytes.ofNat written → last = written

theorem commits_posted (finds : Account.FindsUser {} txn token now (some user)) {seen : Option (Option GoString)}
    {last : Nat} (isLast : IsLast last seen.join) (few : last + 1 < numbers)
    (fits : now < 2 ^ 64 ∧ user.length < 2 ^ 64) (text : Bytes) :
    Commits isSecure lifetime sheet
      (((txn.read (ascii "counters", ascii "posts") seen).write (ascii "counters", ascii "posts")
          (some (Bytes.ofNat (last + 1)))).write (ascii "posts", postKey (last + 1))
        (some (postRow ⟨last + 1, user, now, text⟩)))
      (.post token text) .posted := by
  intro store state stores current
  rw [KvTxn.current_write, KvTxn.current_write, KvTxn.current_read] at current
  obtain ⟨current, rfl⟩ := current
  have same : last = state.written := by
    rw [Option.join_some, stores.counted] at isLast
    by_cases isNew : state.written = 0
    · rw [ite_eq_left isNew] at isLast; exact isLast.trans isNew.symm
    · rw [ite_eq_right isNew] at isLast; exact isLast _ stores.sound.written rfl
  subst same
  refine ⟨_, .post (finds.isUser stores.accounts current) few, ?_⟩
  rw [KvTxn.apply_put, KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_of_writes_nil finds.writes_of_some]
  exact stores.added (post := ⟨state.written + 1, user, now, text⟩) rfl few fits

section delete
variable {number : Nat} {seen : Option (Option GoString)}

theorem commits_missing (finds : Account.FindsUser {} txn token now (some user)) (small : number ≤ numbers)
    (isMissing : seen.join = none) :
    Commits isSecure lifetime sheet (txn.read (ascii "posts", postKey number) seen) (.delete token number) .missing := by
  intro store state stores current
  rw [KvTxn.current_read] at current
  obtain ⟨current, rfl⟩ := current
  refine ⟨_, .missing (finds.isUser stores.accounts current) fun post mem same => ?_, ?_⟩
  · have := (stores.post_row small).2 ⟨post, mem, same, rfl⟩
    rw [Option.join_some, this] at isMissing; cases isMissing
  · rw [KvTxn.apply_read, KvTxn.apply_of_writes_nil finds.writes_of_some]; exact stores

theorem commits_notOwn (finds : Account.FindsUser {} txn token now (some user)) (small : number ≤ numbers)
    {value : Bytes} (isRow : seen.join = some value) (isOther : ∀ post, Fits post → value = postRow post → post.author ≠ user) :
    Commits isSecure lifetime sheet (txn.read (ascii "posts", postKey number) seen) (.delete token number) .notOwn := by
  intro store state stores current
  rw [KvTxn.current_read] at current
  obtain ⟨current, rfl⟩ := current
  obtain ⟨post, mem, rfl, same⟩ := (stores.post_row small).1 isRow
  refine ⟨_, .notOwn (finds.isUser stores.accounts current) mem (isOther post (stores.sound.allFit mem) same), ?_⟩
  rw [KvTxn.apply_read, KvTxn.apply_of_writes_nil finds.writes_of_some]; exact stores

theorem commits_deleted (finds : Account.FindsUser {} txn token now (some user)) (small : number ≤ numbers)
    {value : Bytes} (isRow : seen.join = some value) (isOwn : ∀ post, Fits post → value = postRow post → post.author = user) :
    Commits isSecure lifetime sheet
      ((txn.read (ascii "posts", postKey number) seen).write (ascii "posts", postKey number) none)
      (.delete token number) .deleted := by
  intro store state stores current
  rw [KvTxn.current_write, KvTxn.current_read] at current
  obtain ⟨current, rfl⟩ := current
  obtain ⟨post, mem, rfl, same⟩ := (stores.post_row small).1 isRow
  have isUser := finds.isUser stores.accounts current
  rw [← isOwn post (stores.sound.allFit mem) same] at isUser
  refine ⟨_, .delete isUser mem, ?_⟩
  rw [KvTxn.apply_delete, KvTxn.apply_read, KvTxn.apply_of_writes_nil finds.writes_of_some]
  exact stores.removed mem

end delete

end commits

end Wandler.Board
