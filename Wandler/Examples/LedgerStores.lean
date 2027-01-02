/-
How a database holds a state of the ledger (`Wandler/Examples/Ledger.lean`).

The model has one list of transfers, and computes balances and entries from it. The database has a
balance and a number of entries for each account, so that a transfer reads and writes five rows, however
many there are:

    accounts        NAME      BALANCE ENTRIES: the balance, and how many entries the account has
    transfers       ID        ID FROM TO AMOUNT
    entries/NAME    NUMBER    ID FROM TO AMOUNT, with the number of the entry as `entryKey` writes it

`Stores accounts store done` says that the tables of the database `store` say the same as the list `done`.
`Opens accounts store` is what the program needs of the database when it first starts. It is `Stores` for
the empty list (`Opens.stores`), and every transfer keeps `Stores` (`Stores.transfer`).
-/
module

public import Wandler.Examples.LedgerFacts
public import Wandler.Kv.Impl
public import Wandler.Kv.NumberKeys
public import Wandler.Kv.Pages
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

/-- The key of the entry with this number. All have 17 digits, so their bytes are in the order of the
numbers. -/
def entryKey (number : Nat) : Bytes := Bytes.ofNat (10 ^ 16 + number)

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

/-- The database `store` holds the state in which the transfers `done` were done. -/
structure Stores (accounts : Accounts) (store : KvStore) (done : Done) : Prop where
  apart : accounts.Apart
  named : ∀ account ∈ accounts, account.1 ≠ []
  fits : allMoney accounts < 2 ^ 63
  sound : Sound accounts done
  few (name : AccountName) : (entries done name).length ≤ maxEntries
  account (name : AccountName) : store !! (ascii "accounts", name) =
    (balance accounts done name).map fun has => accountRow has.toNat (entries done name).length
  transfer (id : TransferId) (row : Bytes) : store !! (ascii "transfers", id) = some row ↔
    ∃ transfer ∈ done, transfer.id = id ∧ row = transfer.row
  entry (name : AccountName) (key row : Bytes) :
    store !! (ascii "entries/" ++ name, key) = some row ↔
      ∃ entry ∈ entries done name, key = entryKey entry.number ∧ row = entry.transfer.row

/-! ## Facts about rows and keys -/

theorem not_mem_name {name : Bytes} (isName : IsName name) : Byte.space ∉ name := fun mem => by
  have no : ¬ (Byte.isAlpha Byte.space ∨ Byte.isDigit Byte.space ∨ Byte.space ∈ ascii "-_") := by
    decide
  exact no (isName.2.2 _ mem)

theorem not_mem_ofNat (n : Nat) : Byte.space ∉ Bytes.ofNat n := fun mem => by
  have := Bytes.ofNat_digit mem
  revert this; decide

theorem cut_accountRow (balance entries : Nat) :
    cutByte Byte.space (accountRow balance entries) =
      some (Bytes.ofNat balance, Bytes.ofNat entries) := by
  unfold accountRow
  rw [List.append_assoc]
  exact cutByte_append (not_mem_ofNat balance) _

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
    exact cutByte_append (not_mem_name valid.id) _
  · simp only [List.append_assoc]
    exact cutByte_append (not_mem_name valid.source) _
  · simp only [List.append_assoc]
    exact cutByte_append (not_mem_name valid.target) _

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

theorem entryKey_injective {n m : Nat} (same : entryKey n = entryKey m) : n = m := by
  have := Bytes.ofNat_injective same; omega

theorem entryKey_lt {n m : Nat} (hn : n ≤ maxEntries) (hm : m ≤ maxEntries) :
    entryKey n < entryKey m ↔ n < m := by
  have length {n : Nat} (hn : n ≤ maxEntries) : (Bytes.ofNat (10 ^ 16 + n)).length = 17 :=
    ofNat_length (k := 16) (by omega) (by omega) (by unfold maxEntries at hn; omega)
  unfold entryKey
  rw [Bytes.ofNat_lt_ofNat (by rw [length hn, length hm])]
  omega

theorem entries_ne_accounts (name : AccountName) : ascii "entries/" ++ name ≠ ascii "accounts" :=
  fun same => by have := congrArg List.head? same; simp [ascii] at this

theorem entries_ne_transfers (name : AccountName) : ascii "entries/" ++ name ≠ ascii "transfers" :=
  fun same => by have := congrArg List.head? same; simp [ascii] at this

/-! ## Opening, and doing a transfer -/

theorem Opens.stores {accounts : Accounts} {store : KvStore} (opens : Opens accounts store) :
    Stores accounts store [] where
  apart := opens.apart
  named := opens.named
  fits := opens.fits
  sound := .start opens.apart
  few _ := Nat.zero_le _
  account name := by
    rw [opens.account, balance_start, Option.map_map]; rfl
  transfer id row := by rw [opens.transfer]; simp
  entry name key row := by rw [opens.entry]; simp [entries]

section stores
variable {accounts : Accounts} {store : KvStore} {done : Done}

/-- What a row of the table `accounts` says. -/
theorem Stores.account_some (stores : Stores accounts store done) {name : AccountName} {row : Bytes}
    (found : store !! (ascii "accounts", name) = some row) :
    ∃ has : Nat, balance accounts done name = some (has : Int) ∧
      row = accountRow has (entries done name).length ∧ (has : Int) ≤ allMoney accounts := by
  rw [stores.account, Option.map_eq_some_iff] at found
  obtain ⟨has, found, rfl⟩ := found
  have := stores.sound.nonneg name has found
  have most := stores.sound.le_total found
  refine ⟨has.toNat, by rw [found, Int.toNat_of_nonneg this], rfl, by omega⟩

theorem Stores.account_none (stores : Stores accounts store done) {name : AccountName} :
    store !! (ascii "accounts", name) = none ↔ balance accounts done name = none := by
  rw [stores.account, Option.map_eq_none_iff]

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

/-- The five rows that a transfer writes, into a database where its source has the balance `has` and
`count` entries, and its target `has'` and `count'`. -/
def doTransfer (transfer : Transfer) (has count has' count' : Nat) (store : KvStore) : KvStore :=
  <[(ascii "entries/" ++ transfer.target, entryKey (count' + 1)) := transfer.row]>
  (<[(ascii "entries/" ++ transfer.source, entryKey (count + 1)) := transfer.row]>
  (<[(ascii "accounts", transfer.target) := accountRow (has' + transfer.amount) (count' + 1)]>
  (<[(ascii "accounts", transfer.source) := accountRow (has - transfer.amount) (count + 1)]>
  (<[(ascii "transfers", transfer.id) := transfer.row]> store))))

theorem Stores.transfer_done (stores : Stores accounts store done) {transfer : Transfer}
    (valid : transfer.Valid) (new : ∀ other ∈ done, other.id ≠ transfer.id) {has has' : Nat}
    (source : balance accounts done transfer.source = some (has : Int))
    (target : balance accounts done transfer.target = some (has' : Int))
    (enough : transfer.amount ≤ has)
    (few : (entries done transfer.source).length < maxEntries)
    (few' : (entries done transfer.target).length < maxEntries) :
    Stores accounts (doTransfer transfer has (entries done transfer.source).length has'
      (entries done transfer.target).length store) (done ++ [transfer]) := by
  have tables : ascii "transfers" ≠ ascii "accounts" := by decide
  refine ⟨stores.apart, stores.named, stores.fits,
    stores.sound.transfer stores.apart valid new source (by rw [target]; rfl) (by omega),
    fun name => ?_, fun name => ?_, fun id row => ?_, fun name key row => ?_⟩
  · by_cases involved : name = transfer.source ∨ name = transfer.target
    · rw [entries_append_involved involved, List.length_append, List.length_singleton]
      rcases involved with rfl | rfl <;> omega
    · rw [entries_append_other involved]; exact stores.few name
  · unfold doTransfer
    simp only [GMap.lookup_insert_eq_iff, Prod.mk.injEq, entries_ne_accounts, tables, false_and,
      ite_false, true_and]
    rw [balance_append]
    by_cases isTarget : name = transfer.target
    · subst isTarget
      rw [ite_eq_left rfl, entries_append_involved (.inr rfl), target,
        change_target valid.two, List.length_append]
      show some _ = some (accountRow (((has' : Int) + transfer.amount).toNat) _)
      rw [show ((has' : Int) + transfer.amount).toNat = has' + transfer.amount by omega]; rfl
    rw [ite_eq_right (Ne.symm isTarget)]
    by_cases isSource : name = transfer.source
    · subst isSource
      rw [ite_eq_left rfl, entries_append_involved (.inl rfl), source, change_source,
        List.length_append]
      show some _ = some (accountRow (((has : Int) + -transfer.amount).toNat) _)
      rw [show ((has : Int) + -transfer.amount).toNat = has - transfer.amount by omega]; rfl
    rw [ite_eq_right (Ne.symm isSource), stores.account, change_other isSource isTarget,
      entries_append_other (by simp [isSource, isTarget])]
    cases balance accounts done name with
    | none => rfl
    | some _ => simp
  · unfold doTransfer
    simp only [GMap.lookup_insert_eq_iff, Prod.mk.injEq, entries_ne_transfers, Ne.symm tables,
      false_and, ite_false, true_and, List.mem_append, List.mem_singleton]
    by_cases same : transfer.id = id
    · subst same
      rw [ite_eq_left rfl, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨transfer, .inr rfl, rfl, rfl⟩
      · rintro ⟨other, mem | rfl, sameId, rfl⟩
        · exact absurd sameId (new other mem)
        · rfl
    · rw [ite_eq_right same, stores.transfer]
      constructor
      · rintro ⟨other, mem, h⟩; exact ⟨other, .inl mem, h⟩
      · rintro ⟨other, mem | rfl, sameId, h⟩
        · exact ⟨other, mem, sameId, h⟩
        · exact absurd sameId same
  · unfold doTransfer
    simp only [GMap.lookup_insert_eq_iff, Prod.mk.injEq, Ne.symm (entries_ne_accounts name),
      Ne.symm (entries_ne_transfers name), false_and, ite_false, List.append_cancel_left_eq]
    -- the entry that an account gets, which has a new number
    have newEntry {name : AccountName} (involved : name = transfer.source ∨ name = transfer.target) :
        (if entryKey ((entries done name).length + 1) = key then some transfer.row
          else store !! (ascii "entries/" ++ name, key)) = some row ↔
        ∃ entry ∈ entries (done ++ [transfer]) name,
          key = entryKey entry.number ∧ row = entry.transfer.row := by
      rw [entries_append_involved involved]
      simp only [List.mem_append, List.mem_singleton]
      by_cases same : entryKey ((entries done name).length + 1) = key
      · rw [ite_eq_left same, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨_, .inr rfl, same.symm, rfl⟩
        · rintro ⟨entry, mem | rfl, isKey, rfl⟩
          · obtain ⟨i, here⟩ := List.mem_iff_getElem?.1 mem
            have inside := (List.getElem?_eq_some_iff.1 here).1
            rw [getElem?_entries, Option.map_eq_some_iff] at here
            obtain ⟨_, -, rfl⟩ := here
            have := entryKey_injective (same.trans isKey)
            dsimp only at this; omega
          · rfl
      · rw [ite_eq_right same, stores.entry]
        constructor
        · rintro ⟨entry, mem, h⟩; exact ⟨entry, .inl mem, h⟩
        · rintro ⟨entry, mem | rfl, isKey, h⟩
          · exact ⟨entry, mem, isKey, h⟩
          · exact absurd isKey.symm same
    by_cases isTarget : name = transfer.target
    · subst isTarget
      simp only [true_and, valid.two, false_and, ite_false]
      exact newEntry (.inr rfl)
    by_cases isSource : name = transfer.source
    · subst isSource
      simp only [true_and, Ne.symm valid.two, false_and, ite_false]
      exact newEntry (.inl rfl)
    simp only [Ne.symm isTarget, Ne.symm isSource, false_and, ite_false]
    rw [stores.entry, entries_append_other (by simp [isSource, isTarget])]

/-! ## What the transactions read -/

/-- The page of a table of entries is the page of the model. -/
theorem Stores.page (stores : Stores accounts store done) {name : AccountName} {page : Page}
    (begins : page.after ≤ maxEntries) {rows : List KvRow}
    (isPage : store.IsPage ⟨ascii "entries/" ++ name, entryKey page.after, page.limit⟩ rows) :
    rows = (page.of (entries done name)).map fun entry =>
      (entryKey entry.number, entry.transfer.row) := by
  refine isPage.unique ?_
  have number {entry : Entry} (mem : entry ∈ entries done name) : entry.number ≤ maxEntries := by
    obtain ⟨i, here⟩ := List.mem_iff_getElem?.1 mem
    have inside := (List.getElem?_eq_some_iff.1 here).1
    have := stores.few name
    rw [getElem?_entries, Option.map_eq_some_iff] at here
    obtain ⟨_, -, rfl⟩ := here
    dsimp only; omega
  have inOrder : (entries done name).Pairwise fun entry later => entry.number < later.number := by
    refine List.pairwise_iff_getElem.2 fun i j inside inside' less => ?_
    have here := List.getElem?_eq_getElem inside
    have here' := List.getElem?_eq_getElem inside'
    generalize (entries done name)[i] = entry at here ⊢
    generalize (entries done name)[j] = later at here' ⊢
    rw [getElem?_entries, Option.map_eq_some_iff] at here here'
    obtain ⟨_, -, rfl⟩ := here
    obtain ⟨_, -, rfl⟩ := here'
    dsimp only; omega
  have inPage {entry : Entry} (mem : entry ∈ page.of (entries done name)) :
      entry ∈ entries done name ∧ page.after < entry.number := by
    have := List.mem_filter.1 (List.mem_of_mem_take mem)
    exact ⟨this.1, by simpa using this.2⟩
  refine ⟨fun key value mem => ?_, ?_, ?_, fun key value found isAfter => ?_⟩
  · obtain ⟨entry, here, same⟩ := List.mem_map.1 mem
    cases same
    obtain ⟨mem, isAfter⟩ := inPage here
    exact ⟨(stores.entry _ _ _).2 ⟨entry, mem, rfl, rfl⟩,
      (entryKey_lt begins (number mem)).2 isAfter⟩
  · rw [List.pairwise_map]
    have sub : (page.of (entries done name)).Sublist (entries done name) :=
      (List.take_sublist _ _).trans List.filter_sublist
    exact (inOrder.sublist sub).imp_of_mem fun mem mem' less =>
      (entryKey_lt (number (inPage mem).1) (number (inPage mem').1)).2 less
  · rw [List.length_map]; exact List.length_take_le _ _
  · obtain ⟨entry, mem, rfl, rfl⟩ := (stores.entry _ _ _).1 found
    have isAfter := (entryKey_lt begins (number mem)).1 isAfter
    have mem' : entry ∈ (entries done name).filter fun entry => page.after < entry.number :=
      List.mem_filter.2 ⟨mem, by simpa using isAfter⟩
    have split := List.take_append_drop page.limit
      ((entries done name).filter fun entry => page.after < entry.number)
    rw [← split] at mem'
    rcases List.mem_append.1 mem' with here | later
    · exact .inl (List.mem_map.2 ⟨entry, here, rfl⟩)
    · have more := List.length_pos_of_mem later
      rw [List.length_drop] at more
      refine .inr ⟨?_, fun row isRow => ?_⟩
      · unfold Page.of; rw [List.length_map, List.length_take]; dsimp only; omega
      · obtain ⟨before, here, rfl⟩ := List.mem_map.1 isRow
        refine (entryKey_lt (number (inPage here).1) (number mem)).2 ?_
        have all := (inOrder.sublist List.filter_sublist :
          ((entries done name).filter fun entry => page.after < entry.number).Pairwise _)
        rw [← split] at all
        exact (List.pairwise_append.1 all).2.2 before here entry later

/-- The rows of all accounts, which are those of a page that is not full, add up to `total`. -/
theorem Stores.total_of_page (stores : Stores accounts store done) {limit : Nat}
    {rows : List KvRow} (isPage : store.IsPage ⟨ascii "accounts", [], limit⟩ rows)
    (short : rows.length < limit) :
    (rows.map fun row => (balance accounts done row.1).getD 0).sum = total accounts done := by
  have sum_perm {a b : List Int} (perm : a.Perm b) : a.sum = b.sum := by
    induction perm with
    | nil => rfl
    | cons _ _ ih => rw [List.sum_cons, List.sum_cons, ih]
    | swap _ _ _ => simp only [List.sum_cons]; omega
    | trans _ _ ih ih' => exact ih.trans ih'
  have nodup : (rows.map (·.1)).Nodup :=
    List.pairwise_map.2 (isPage.inOrder.imp fun {a b} less (same : a.1 = b.1) =>
      KvStore.bytes_lt_irrefl b.1 (same ▸ less))
  have perm : (rows.map (·.1)).Perm (accounts.map (·.1)) := by
    refine (List.perm_ext_iff_of_nodup nodup stores.apart).2 fun name => ?_
    constructor
    · intro mem
      obtain ⟨⟨_, value⟩, isRow, rfl⟩ := List.mem_map.1 mem
      obtain ⟨has, found, -⟩ := stores.account_some (isPage.isHere _ _ isRow).1
      exact mem_names_of_balance (by rw [found]; rfl)
    · intro mem
      obtain ⟨account, isAccount, rfl⟩ := List.mem_map.1 mem
      have nonempty := stores.named account isAccount
      have found : (store !! (ascii "accounts", account.1)).isSome := by
        rw [stores.account, Option.isSome_map, isSome_balance, lookup_of_mem stores.apart isAccount]
        rfl
      obtain ⟨row, found⟩ := Option.isSome_iff_exists.1 found
      refine List.mem_map.2 ⟨(account.1, row), (isPage.mem_iff short _ _).2 ⟨found, ?_⟩, rfl⟩
      cases name : account.1 with
      | nil => exact absurd name nonempty
      | cons _ _ => exact List.Lex.nil
  have := sum_perm (perm.map fun name => (balance accounts done name).getD 0)
  rw [List.map_map, List.map_map] at this
  exact this

/-! ## Results that the database says

The program answers a request that only reads from what it has read. So its result is a function of the
database: two states that one database holds give the same one (`Stores.look_unique`). -/

/-- The result of an action that only reads, after the transfers `done`. -/
def look (accounts : Accounts) (done : Done) : Action → Result
  | .balance name => match balance accounts done name with
    | some has => .balance has
    | none => .missing
  | .entries name page => match balance accounts done name with
    | some has => .entries has (page.of (entries done name))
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

/-- Every page that a request asks for begins at a number that an entry may have. -/
def Action.Begins : Action → Prop
  | .entries _ page => page.after ≤ maxEntries
  | _ => True

theorem Stores.look_unique (stores : Stores accounts store done) {done' : Done}
    (stores' : Stores accounts store done') {action : Action} (begins : action.Begins) :
    look accounts done action = look accounts done' action := by
  have sameBalance (name : AccountName) : balance accounts done name = balance accounts done' name := by
    have same := (stores.account name).symm.trans (stores'.account name)
    cases found : balance accounts done name <;> cases found' : balance accounts done' name <;>
      rw [found, found'] at same
    · cases same
    · cases same
    · have nonneg := stores.sound.nonneg _ _ found
      have nonneg' := stores'.sound.nonneg _ _ found'
      have cut := congrArg (cutByte Byte.space) (Option.some.inj same)
      rw [cut_accountRow, cut_accountRow, Option.some.injEq, Prod.mk.injEq] at cut
      have := Bytes.ofNat_injective cut.1
      congr 1; omega
  cases action with
  | balance name => simp only [look, sameBalance]
  | entries name page =>
    simp only [look, sameBalance]
    have isPage := store.isPage_page ⟨ascii "entries/" ++ name, entryKey page.after, page.limit⟩
    have same := (stores.page begins isPage).symm.trans (stores'.page begins isPage)
    have valid {done : Done} (sound : Sound accounts done) {entry : Entry}
        (mem : entry ∈ page.of (entries done name)) : entry.transfer.Valid :=
      sound.valid _ (mem_entries (List.mem_filter.1 (List.mem_of_mem_take mem)).1).1
    have listed {a b : List Entry} (validA : ∀ entry ∈ a, entry.transfer.Valid)
        (validB : ∀ entry ∈ b, entry.transfer.Valid)
        (same : (a.map fun entry => (entryKey entry.number, entry.transfer.row)) =
          b.map fun entry => (entryKey entry.number, entry.transfer.row)) : a = b := by
      induction a generalizing b with
      | nil => cases b with
        | nil => rfl
        | cons _ _ => cases same
      | cons entry a ih => cases b with
        | nil => cases same
        | cons entry' b =>
          rw [List.map_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
          have number := entryKey_injective same.1.1
          have transfer := (validA entry List.mem_cons_self).row_injective
            (validB entry' List.mem_cons_self) same.1.2
          rw [ih (fun e mem => validA e (List.mem_cons_of_mem _ mem))
            (fun e mem => validB e (List.mem_cons_of_mem _ mem)) same.2]
          cases entry; cases entry'; cases number; cases transfer; rfl
    rw [listed (fun _ => valid stores.sound) (fun _ => valid stores'.sound) same]
  | total =>
    show Result.total _ = Result.total _
    rw [stores.sound.total, stores'.sound.total]
  | _ => rfl

/-- The result of an action that only reads, from the database, if it holds a state of the ledger. -/
def lookIn (accounts : Accounts) (action : Action) (store : KvStore) : Option Result :=
  open Classical in
  if holds : ∃ done, Stores accounts store done then some (look accounts holds.choose action) else none

theorem Stores.lookIn (stores : Stores accounts store done) {action : Action}
    (begins : action.Begins) : lookIn accounts action store = some (look accounts done action) := by
  have holds : ∃ done, Stores accounts store done := ⟨_, stores⟩
  unfold Ledger.lookIn
  rw [dite_eq_left holds, holds.choose_spec.look_unique stores begins]

end stores

end Wandler.Ledger
