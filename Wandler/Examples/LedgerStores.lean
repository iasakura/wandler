/-
How a database holds a state of the ledger (`Wandler/Examples/Ledger.lean`).

The model has one list of transfers, and computes balances and entries from it. The database has a
balance and a number of entries for each account, so that a transfer reads and writes five rows, however
many there are:

    accounts        NAME      BALANCE ENTRIES: the balance, and how many entries the account has
    transfers       ID        ID FROM TO AMOUNT
    entries/NAME    NUMBER    ID FROM TO AMOUNT, with the number of the entry as `numberKey` writes it

`rows accounts done` are the rows of these tables after the transfers `done`, and `Stores accounts store done` says that
the database `store` has them.
`Opens accounts store` is what the program needs of the database when it first starts. It is `Stores` for
the empty list (`Opens.stores`), and every transfer keeps `Stores` (`Stores.transfer`).
-/
module

public import Wandler.Examples.LedgerFacts
public import Wandler.Kv.Impl
public import Wandler.Kv.Tables
public import Wandler.Http.Cut

@[expose] public section

noncomputable section

namespace Wandler.Ledger

open Perennial

/-! ## The rows -/

/-- `ID FROM TO AMOUNT` -/
def Transfer.row (transfer : Transfer) : Bytes :=
  transfer.id ++ ascii " " ++ transfer.source ++ ascii " " ++ transfer.target ++ ascii " " ++
    Bytes.ofNat transfer.amount

/-- `BALANCE ENTRIES` -/
def accountRow (balance entries : Nat) : Bytes :=
  Bytes.ofNat balance ++ ascii " " ++ Bytes.ofNat entries

/-- How many entries an account may have: `10 ^ 16`. -/
abbrev maxEntries : Nat := 10 ^ 16

/-- The key of the entry with this number. -/
abbrev entryKey (number : Nat) : Bytes := numberKey number

/-- The database `store` is one in which the accounts `accounts` have just been opened: no two have one
name, the sum of their balances fits into 64 bits, and no transfer was done. -/
structure Opens (accounts : Accounts) (store : KvStore) : Prop where
  apart : accounts.Apart
  named : ∀ account ∈ accounts, account.1 ≠ []
  fits : allMoney accounts < 2 ^ 63
  account (name : AccountName) : store !! (ascii "accounts", name) =
    (accounts.lookup name).map fun first : Nat => accountRow first 0
  transfer (id : TransferId) : store !! (ascii "transfers", id) = none
  entry (name : AccountName) (key : Bytes) : store !! (ascii "entries/" ++ name, key) = none

/-- The tables. -/
inductive Table where
  | accounts
  | transfers
  | entries (name : AccountName)

def Table.name : Table → Bytes
  | .accounts => ascii "accounts"
  | .transfers => ascii "transfers"
  | .entries name => ascii "entries/" ++ name

/-- The rows of each table, as pairs of a key and a value. Every account has a balance. -/
def rows (accounts : Accounts) (done : Done) : Table → List KvRow
  | .accounts => accounts.map fun account => (account.1,
      accountRow ((balance accounts done account.1).getD 0).toNat (entries done account.1).length)
  | .transfers => done.map fun transfer => (transfer.id, transfer.row)
  | .entries name => (entries done name).map fun entry => (entryKey entry.number, entry.transfer.row)

/-- The database `store` holds the state in which the transfers `done` were done. -/
structure Stores (accounts : Accounts) (store : KvStore) (done : Done) : Prop where
  apart : accounts.Apart
  named : ∀ account ∈ accounts, account.1 ≠ []
  fits : allMoney accounts < 2 ^ 63
  sound : Sound accounts done
  few (name : AccountName) : (entries done name).length ≤ maxEntries
  holds : store.Holds Table.name (rows accounts done)

/-! ## Facts about rows and keys -/

theorem cut_accountRow (balance entries : Nat) :
    cutByte Byte.space (accountRow balance entries) =
      some (Bytes.ofNat balance, Bytes.ofNat entries) := by
  unfold accountRow
  rw [List.append_assoc]
  exact cutByte_append (Bytes.ofNat_no_space balance) _

theorem Transfer.Valid.cut {transfer : Transfer} (valid : transfer.Valid) :
    cutByte Byte.space transfer.row =
        some (transfer.id, transfer.source ++ ascii " " ++ transfer.target ++ ascii " " ++
          Bytes.ofNat transfer.amount) ∧
      cutByte Byte.space (transfer.source ++ ascii " " ++ transfer.target ++ ascii " " ++
          Bytes.ofNat transfer.amount) =
        some (transfer.source, transfer.target ++ ascii " " ++ Bytes.ofNat transfer.amount) ∧
      cutByte Byte.space (transfer.target ++ ascii " " ++ Bytes.ofNat transfer.amount) =
        some (transfer.target, Bytes.ofNat transfer.amount) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Transfer.row
    simp only [List.append_assoc]
    exact cutByte_append (valid.id.no_space) _
  · simp only [List.append_assoc]
    exact cutByte_append (valid.source.no_space) _
  · simp only [List.append_assoc]
    exact cutByte_append (valid.target.no_space) _

/-- A row is of one transfer. -/
theorem Transfer.Valid.row_injective {transfer other : Transfer} (valid : transfer.Valid)
    (valid' : other.Valid) (same : transfer.row = other.row) : transfer = other := by
  obtain ⟨a, b, c⟩ := valid.cut
  obtain ⟨a', b', c'⟩ := valid'.cut
  rw [same, a', Option.some.injEq, Prod.mk.injEq] at a
  rw [← a.2, b', Option.some.injEq, Prod.mk.injEq] at b
  rw [← b.2, c', Option.some.injEq, Prod.mk.injEq] at c
  cases transfer; cases other
  cases a.1; cases b.1; cases c.1; cases Bytes.ofNat_injective c.2; rfl

theorem Table.name_injective {table table' : Table} (same : table.name = table'.name) : table = table' := by
  cases table <;> cases table' <;> simp_all [Table.name, ascii]

/-- A row of the table `accounts`. -/
theorem mem_account_rows {accounts : Accounts} (apart : accounts.Apart) {done : Done} {name : AccountName}
    {value : Bytes} : (name, value) ∈ rows accounts done .accounts ↔
      ∃ has, balance accounts done name = some has ∧
        value = accountRow has.toNat (entries done name).length := by
  simp only [rows, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨account, mem, rfl, rfl⟩
    obtain ⟨has, found⟩ := Option.isSome_iff_exists.1 (by
      rw [isSome_balance, lookup_of_mem apart mem]; rfl : (balance accounts done account.1).isSome)
    exact ⟨has, found, by rw [found]; rfl⟩
  · rintro ⟨has, found, rfl⟩
    obtain ⟨account, mem, rfl⟩ := List.mem_map.1 (mem_names_of_balance (by rw [found]; rfl))
    exact ⟨account, mem, rfl, by rw [found]; rfl⟩

/-! ## Opening, and doing a transfer -/

theorem Opens.stores {accounts : Accounts} {store : KvStore} (opens : Opens accounts store) :
    Stores accounts store [] where
  apart := opens.apart
  named := opens.named
  fits := opens.fits
  sound := .start opens.apart
  few _ := Nat.zero_le _
  holds table key value := by
    cases table with
    | accounts =>
      rw [mem_account_rows opens.apart, balance_start]
      show store !! (ascii "accounts", key) = _ ↔ _
      rw [opens.account]
      cases accounts.lookup key <;> simp [entries, eq_comm]
    | transfers =>
      show store !! (ascii "transfers", key) = _ ↔ _
      rw [opens.transfer]; simp [rows]
    | entries name =>
      show store !! (ascii "entries/" ++ name, key) = _ ↔ _
      rw [opens.entry]; simp [rows, entries]

section stores
variable {accounts : Accounts} {store : KvStore} {done : Done}

/-- What a row of the table `accounts` says. -/
theorem Stores.account_some (stores : Stores accounts store done) {name : AccountName} {row : Bytes}
    (found : store !! (ascii "accounts", name) = some row) :
    ∃ has : Nat, balance accounts done name = some (has : Int) ∧
      row = accountRow has (entries done name).length ∧ (has : Int) ≤ allMoney accounts := by
  obtain ⟨has, isBalance, rfl⟩ := (mem_account_rows stores.apart).1 ((stores.holds .accounts name row).1 found)
  have := stores.sound.nonneg name has isBalance
  have most := stores.sound.le_total isBalance
  refine ⟨has.toNat, by rw [isBalance, Int.toNat_of_nonneg this], rfl, by omega⟩

theorem Stores.account_none (stores : Stores accounts store done) {name : AccountName} :
    store !! (ascii "accounts", name) = none ↔ balance accounts done name = none := by
  refine (stores.holds.none (table := .accounts)).trans ?_
  simp only [mem_account_rows stores.apart]
  cases balance accounts done name <;> simp

theorem Stores.transfer (stores : Stores accounts store done) (id : TransferId) (row : Bytes) :
    store !! (ascii "transfers", id) = some row ↔ ∃ transfer ∈ done, transfer.id = id ∧ row = transfer.row :=
  (stores.holds .transfers id row).trans (by simp [rows, eq_comm])

theorem entries_append_involved {transfer : Transfer} {name : AccountName}
    (involved : name = transfer.source ∨ name = transfer.target) :
    entries (done ++ [transfer]) name =
      entries done name ++ [⟨(entries done name).length + 1, transfer⟩] := by
  have one : involving [transfer] name = [transfer] := by simp [involving, involved]
  rw [length_entries, entries_eq, entries_eq, involving_append, one, List.zipIdx_append,
    List.map_append]
  simp [Nat.add_comm]

theorem entries_append_other {transfer : Transfer} {name : AccountName}
    (other : ¬ (name = transfer.source ∨ name = transfer.target)) :
    entries (done ++ [transfer]) name = entries done name := by
  have none : involving [transfer] name = [] := by simp [involving, other]
  rw [entries_eq, entries_eq, involving_append, none, List.append_nil]

/-- The entries of an account are numbered from 1 to how many there are. -/
theorem number_le {name : AccountName} {entry : Entry} (mem : entry ∈ entries done name) :
    entry.number ≤ (entries done name).length := by
  obtain ⟨i, here⟩ := List.mem_iff_getElem?.1 mem
  have inside := (List.getElem?_eq_some_iff.1 here).1
  rw [getElem?_entries, Option.map_eq_some_iff] at here
  obtain ⟨_, -, rfl⟩ := here
  exact inside

theorem entries_inOrder (done : Done) (name : AccountName) :
    (entries done name).Pairwise fun entry later => entry.number < later.number := by
  refine List.pairwise_iff_getElem.2 fun i j inside inside' less => ?_
  have here := List.getElem?_eq_getElem inside
  have here' := List.getElem?_eq_getElem inside'
  rw [getElem?_entries, Option.map_eq_some_iff] at here here'
  obtain ⟨_, -, same⟩ := here
  obtain ⟨_, -, same'⟩ := here'
  rw [← same, ← same']; dsimp only; omega

/-- The five rows that a transfer writes, into a database where its source has the balance `has` and
`count` entries, and its target `has'` and `count'`. -/
def doTransfer (transfer : Transfer) (has count has' count' : Nat) (store : KvStore) : KvStore :=
  <[((Table.entries transfer.target).name, entryKey (count' + 1)) := transfer.row]>
  (<[((Table.entries transfer.source).name, entryKey (count + 1)) := transfer.row]>
  (<[(Table.accounts.name, transfer.target) := accountRow (has' + transfer.amount) (count' + 1)]>
  (<[(Table.accounts.name, transfer.source) := accountRow (has - transfer.amount) (count + 1)]>
  (<[(Table.transfers.name, transfer.id) := transfer.row]> store))))

theorem Stores.transfer_done (stores : Stores accounts store done) {transfer : Transfer}
    (valid : transfer.Valid) (new : ∀ other ∈ done, other.id ≠ transfer.id) {has has' : Nat}
    (source : balance accounts done transfer.source = some (has : Int))
    (target : balance accounts done transfer.target = some (has' : Int))
    (enough : transfer.amount ≤ has)
    (few : (entries done transfer.source).length < maxEntries)
    (few' : (entries done transfer.target).length < maxEntries) :
    Stores accounts (doTransfer transfer has (entries done transfer.source).length has'
      (entries done transfer.target).length store) (done ++ [transfer]) := by
  refine ⟨stores.apart, stores.named, stores.fits,
    stores.sound.transfer stores.apart valid new source (by rw [target]; rfl) (by omega),
    fun name => ?_, fun table key value => ?_⟩
  · by_cases involved : name = transfer.source ∨ name = transfer.target
    · rw [entries_append_involved involved, List.length_append, List.length_singleton]
      rcases involved with rfl | rfl <;> omega
    · rw [entries_append_other involved]; exact stores.few name
  have was := stores.holds table key value
  unfold doTransfer
  simp only [KvStore.lookup_put Table.name_injective]
  cases table <;> simp only [reduceCtorEq, false_and, ite_false, true_and, Table.entries.injEq]
  case accounts =>
    refine KvStore.changed (KvStore.changed was Iff.rfl) ?_
    rw [mem_account_rows stores.apart, mem_account_rows stores.apart, balance_append]
    by_cases isTarget : transfer.target = key
    · subst isTarget
      simp [target, change_target valid.two, entries_append_involved (.inr rfl),
        show ((has' : Int) + transfer.amount).toNat = has' + transfer.amount by omega]
    by_cases isSource : transfer.source = key
    · subst isSource
      simp [isTarget, source, change_source, entries_append_involved (.inl rfl),
        show ((has : Int) + -transfer.amount).toNat = has - transfer.amount by omega]
    simp [isTarget, isSource, change_other (Ne.symm isSource) (Ne.symm isTarget),
      entries_append_other (not_or.2 ⟨Ne.symm isSource, Ne.symm isTarget⟩)]
  case transfers =>
    refine KvStore.added was (fun isId mem => ?_) (by simp [rows]; grind)
    obtain ⟨other, isDone, same, -⟩ := (stores.transfer key value).1 (was.2 mem)
    exact new other isDone (same.trans isId.symm)
  case entries name =>
    -- the entry that an account gets, which has a new number
    have newEntry (involved : name = transfer.source ∨ name = transfer.target) :=
      KvStore.added (here := entryKey ((entries done name).length + 1) = key) (written := transfer.row)
        (After := (key, value) ∈ rows accounts (done ++ [transfer]) (.entries name)) was
        (fun isKey mem => by
          obtain ⟨entry, isEntry, same⟩ := List.mem_map.1 mem
          have := numberKey_injective ((congrArg Prod.fst same).trans isKey.symm)
          have := number_le isEntry
          omega)
        (by simp [rows, entries_append_involved involved, eq_comm])
    by_cases isTarget : transfer.target = name
    · subst isTarget
      simpa [valid.two] using newEntry (.inr rfl)
    by_cases isSource : transfer.source = name
    · subst isSource
      simpa [isTarget] using newEntry (.inl rfl)
    simpa [isTarget, isSource, rows, entries_append_other (not_or.2 ⟨Ne.symm isSource, Ne.symm isTarget⟩)]
      using was

/-! ## What the transactions read -/

/-- The page of a table of entries is the page of the model. -/
theorem Stores.page (stores : Stores accounts store done) {name : AccountName} {page : Page}
    (begins : page.after ≤ maxEntries) {found : List KvRow}
    (isPage : store.IsPage ⟨ascii "entries/" ++ name, entryKey page.after, page.limit⟩ found) :
    found = (page.of Entry.number (entries done name)).map fun entry =>
      (entryKey entry.number, entry.transfer.row) :=
  stores.holds.page (table := .entries name) isPage rfl (entries_inOrder done name)
    (fun _ mem => Nat.le_trans (number_le mem) (stores.few name)) begins

/-- The rows of all accounts, which are those of a page that is not full, add up to `total`. -/
theorem Stores.total_of_page (stores : Stores accounts store done) {limit : Nat}
    {found : List KvRow} (isPage : store.IsPage ⟨ascii "accounts", [], limit⟩ found)
    (short : found.length < limit) :
    (found.map fun row => (balance accounts done row.1).getD 0).sum = total accounts done := by
  have sum_perm {a b : List Int} (perm : a.Perm b) : a.sum = b.sum := by
    induction perm with
    | nil => rfl
    | cons _ _ ih => rw [List.sum_cons, List.sum_cons, ih]
    | swap _ _ _ => simp only [List.sum_cons]; omega
    | trans _ _ ih ih' => exact ih.trans ih'
  have perm := stores.holds.whole (table := .accounts) isPage short
    (List.pairwise_map.2 ((List.pairwise_map.1 stores.apart).imp fun differ same => differ (Prod.mk.inj same).1))
    (fun row mem => by obtain ⟨account, isAccount, rfl⟩ := List.mem_map.1 mem; exact stores.named account isAccount)
  rw [sum_perm (perm.map fun row => (balance accounts done row.1).getD 0)]
  simp only [rows, List.map_map]; rfl

/-! ## Actions that only read -/

/-- The result of an action that only reads, after the transfers `done`. -/
def look (accounts : Accounts) (done : Done) : Action → Result
  | .balance name => match balance accounts done name with
    | some has => .balance has
    | none => .missing
  | .entries name page => match balance accounts done name with
    | some has => .entries has (page.of Entry.number (entries done name))
    | none => .missing
  | .total => .total (total accounts done)
  | _ => .unavailable

theorem step_look (accounts : Accounts) (done : Done) (action : Action) :
    Step accounts done action (look accounts done action) done := by
  cases action with
  | balance name =>
    cases found : balance accounts done name with
    | none => simp only [look, found]; exact .balanceMissing found
    | some _ => simp only [look, found]; exact .balance found
  | entries name page =>
    cases found : balance accounts done name with
    | none => simp only [look, found]; exact .entriesMissing found
    | some _ => simp only [look, found]; exact .entries found
  | total => exact .total
  | _ => exact .unavailable

end stores

end Wandler.Ledger
