/-
Facts about the states of the ledger (`Wandler/Examples/Ledger.lean`): what a transfer does to the
balances, to their sum and to the entries.

`Sound accounts done` is what holds of `done` whenever it is the state of the ledger: no two transfers
have one ID, no balance is negative, and the sum is what it was at first. `Sound.transfer` says that a
transfer which the model allows keeps it so. The program needs this too: it adds 64-bit numbers, and
they fit because no balance is more than the sum (`Sound.le_total`).
-/
module

public import Wandler.Examples.Ledger

@[expose] public section

noncomputable section

namespace Wandler.Ledger

/-! ## Sums -/

theorem sum_map_add {α : Type} (list : List α) (f g : α → Int) :
    (list.map fun a => f a + g a).sum = (list.map f).sum + (list.map g).sum := by
  induction list with
  | nil => rfl
  | cons a list ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- A sum with one summand that counts. -/
theorem sum_map_single {names : List AccountName} (nodup : names.Nodup) {name : AccountName}
    (mem : name ∈ names) (amount : Int) :
    (names.map fun other => if other = name then amount else 0).sum = amount := by
  have none {names : List AccountName} (notMem : name ∉ names) :
      (names.map fun other => if other = name then amount else 0).sum = 0 := by
    induction names with
    | nil => rfl
    | cons other names ih =>
      rw [List.mem_cons, not_or] at notMem
      rw [List.map_cons, List.sum_cons, ite_eq_right (Ne.symm notMem.1), ih notMem.2]; rfl
  induction names with
  | nil => cases mem
  | cons other names ih =>
    obtain ⟨notMem, nodup⟩ := List.nodup_cons.1 nodup
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 mem with rfl | mem
    · rw [ite_eq_left rfl, none notMem]; omega
    · rw [ite_eq_right (fun same : other = name => notMem (by rw [same]; exact mem)), ih nodup mem]; omega

/-- A number that is not negative is at most the sum of several. -/
theorem le_sum {list : List Int} (nonneg : ∀ a ∈ list, 0 ≤ a) {a : Int} (mem : a ∈ list) :
    a ≤ list.sum := by
  have sum_nonneg {list : List Int} (nonneg : ∀ a ∈ list, 0 ≤ a) : 0 ≤ list.sum := by
    induction list with
    | nil => exact Int.le_refl 0
    | cons a list ih =>
      have := nonneg a List.mem_cons_self
      have := ih fun b hb => nonneg b (List.mem_cons_of_mem _ hb)
      rw [List.sum_cons]; omega
  induction list with
  | nil => cases mem
  | cons b list ih =>
    have here := nonneg b List.mem_cons_self
    have rest : ∀ a ∈ list, 0 ≤ a := fun a ha => nonneg a (List.mem_cons_of_mem _ ha)
    rw [List.sum_cons]
    rcases List.mem_cons.1 mem with rfl | mem
    · have := sum_nonneg rest; omega
    · have := ih rest mem; omega

theorem allMoney_nonneg (accounts : Accounts) : 0 ≤ allMoney accounts := by
  unfold allMoney
  induction accounts with
  | nil => exact Int.le_refl 0
  | cons account accounts ih => rw [List.map_cons, List.sum_cons]; omega

/-! ## Accounts -/

/-- The accounts can be those of a ledger: no two have one name. -/
abbrev Accounts.Apart (accounts : Accounts) : Prop := (accounts.map (·.1)).Nodup

theorem lookup_of_mem {accounts : Accounts} (apart : accounts.Apart) {name : AccountName}
    {first : Nat} (mem : (name, first) ∈ accounts) : accounts.lookup name = some first := by
  induction accounts with
  | nil => cases mem
  | cons account accounts ih =>
    obtain ⟨notMem, apart⟩ := List.nodup_cons.1 apart
    rw [List.lookup_cons]
    rcases List.mem_cons.1 mem with rfl | mem
    · simp
    · have other : name ≠ account.1 := fun same =>
        notMem (List.mem_map.2 ⟨_, mem, same⟩)
      rw [show (name == account.1) = false by simpa using other]
      exact ih apart mem

theorem mem_of_lookup {accounts : Accounts} {name : AccountName} {first : Nat}
    (found : accounts.lookup name = some first) : (name, first) ∈ accounts := by
  obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.1 found
  simp

/-! ## What a transfer does to the balances -/

section balances
variable {accounts : Accounts} {done : Done} {transfer : Transfer} {name : AccountName}

theorem balance_start (accounts : Accounts) (name : AccountName) :
    balance accounts [] name = (accounts.lookup name).map fun first : Nat => (first : Int) := by
  unfold balance; simp

theorem balance_append (accounts : Accounts) (done : Done) (transfer : Transfer)
    (name : AccountName) : balance accounts (done ++ [transfer]) name =
      (balance accounts done name).map (· + transfer.change name) := by
  unfold balance
  cases accounts.lookup name with
  | none => rfl
  | some first =>
    simp only [Option.map_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Option.some.injEq]
    omega

/-- There is an account or not, whatever was done. -/
theorem isSome_balance (accounts : Accounts) (done : Done) (name : AccountName) :
    (balance accounts done name).isSome = (accounts.lookup name).isSome := by
  unfold balance; rw [Option.isSome_map]

theorem mem_names_of_balance (found : (balance accounts done name).isSome) :
    name ∈ accounts.map (·.1) := by
  rw [isSome_balance, Option.isSome_iff_exists] at found
  obtain ⟨first, found⟩ := found
  exact List.mem_map.2 ⟨_, mem_of_lookup found, rfl⟩

theorem change_source (transfer : Transfer) :
    transfer.change transfer.source = -transfer.amount := ite_eq_left rfl

theorem change_target (apart : transfer.source ≠ transfer.target) :
    transfer.change transfer.target = transfer.amount := by
  unfold Transfer.change; rw [ite_eq_right (Ne.symm apart), ite_eq_left rfl]

/-- A transfer changes only its two accounts. -/
theorem change_other (notSource : name ≠ transfer.source) (notTarget : name ≠ transfer.target) :
    transfer.change name = 0 := by
  unfold Transfer.change; rw [ite_eq_right notSource, ite_eq_right notTarget]

theorem total_start (apart : accounts.Apart) :
    total accounts [] = allMoney accounts := by
  unfold total allMoney
  refine congrArg List.sum (List.map_congr_left fun account mem => ?_)
  rw [balance_start, lookup_of_mem apart mem]; rfl

/-- What the source loses, the target gets. -/
theorem total_append (apart : accounts.Apart) (two : transfer.source ≠ transfer.target)
    (source : (balance accounts done transfer.source).isSome)
    (target : (balance accounts done transfer.target).isSome) :
    total accounts (done ++ [transfer]) = total accounts done := by
  have changes : total accounts (done ++ [transfer]) =
      total accounts done + ((accounts.map (·.1)).map transfer.change).sum := by
    unfold total
    rw [List.map_map, ← sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun account mem => ?_)
    have found : (balance accounts done account.1).isSome := by
      rw [isSome_balance, lookup_of_mem apart mem]; rfl
    obtain ⟨has, found⟩ := Option.isSome_iff_exists.1 found
    rw [balance_append, found]; rfl
  have split : transfer.change = fun name => (if name = transfer.source then -(transfer.amount : Int) else 0) +
      (if name = transfer.target then (transfer.amount : Int) else 0) := by
    funext name
    unfold Transfer.change
    by_cases isSource : name = transfer.source
    · rw [ite_eq_left isSource, ite_eq_left isSource, ite_eq_right (isSource ▸ two)]; omega
    · rw [ite_eq_right isSource, ite_eq_right isSource]; omega
  rw [changes, split, sum_map_add, sum_map_single apart (mem_names_of_balance source),
    sum_map_single apart (mem_names_of_balance target)]
  omega

end balances

/-! ## What holds of every state -/

/-- A transfer as a client may ask for it. -/
structure Transfer.Valid (transfer : Transfer) : Prop where
  id : IsName transfer.id
  source : IsName transfer.source
  target : IsName transfer.target
  two : transfer.source ≠ transfer.target
  positive : 1 ≤ transfer.amount

structure Sound (accounts : Accounts) (done : Done) : Prop where
  valid : ∀ transfer ∈ done, transfer.Valid
  /-- No transfer is of more than all the money. -/
  small : ∀ transfer ∈ done, (transfer.amount : Int) ≤ allMoney accounts
  /-- One ID is one transfer. -/
  once : done.Pairwise fun transfer later => transfer.id ≠ later.id
  nonneg : ∀ (name : AccountName) (has : Int), balance accounts done name = some has → 0 ≤ has
  total : total accounts done = allMoney accounts

theorem Sound.start {accounts : Accounts} (apart : accounts.Apart) : Sound accounts [] where
  valid := nofun
  small := nofun
  once := .nil
  nonneg name has found := by
    rw [balance_start] at found
    obtain ⟨first, -, rfl⟩ := Option.map_eq_some_iff.1 found
    omega
  total := total_start apart

/-- No balance is more than all the money. -/
theorem Sound.le_total {accounts : Accounts} {done : Done} (sound : Sound accounts done)
    {name : AccountName} {has : Int} (found : balance accounts done name = some has) :
    has ≤ allMoney accounts := by
  obtain ⟨account, mem, rfl⟩ := List.mem_map.1 (mem_names_of_balance (by rw [found]; rfl))
  rw [← sound.total]
  refine le_sum (fun a here => ?_) (List.mem_map.2 ⟨account, mem, by rw [found]; rfl⟩)
  obtain ⟨other, -, rfl⟩ := List.mem_map.1 here
  cases other' : balance accounts done other.1 with
  | none => exact Int.le_refl 0
  | some has => exact sound.nonneg _ _ other'

theorem Sound.transfer {accounts : Accounts} {done : Done} (sound : Sound accounts done)
    (apart : accounts.Apart) {transfer : Transfer} (valid : transfer.Valid) {has : Int}
    (new : ∀ other ∈ done, other.id ≠ transfer.id)
    (source : balance accounts done transfer.source = some has)
    (target : (balance accounts done transfer.target).isSome) (enough : transfer.amount ≤ has) :
    Sound accounts (done ++ [transfer]) where
  valid other mem := by
    rcases List.mem_append.1 mem with mem | mem
    · exact sound.valid other mem
    · cases List.mem_singleton.1 mem; exact valid
  small other mem := by
    rcases List.mem_append.1 mem with mem | mem
    · exact sound.small other mem
    · cases List.mem_singleton.1 mem
      exact Int.le_trans enough (sound.le_total source)
  once := List.pairwise_append.2 ⟨sound.once, List.pairwise_singleton _ _, fun other mem last isLast =>
    List.mem_singleton.1 isLast ▸ new other mem⟩
  nonneg name now found := by
    rw [balance_append] at found
    obtain ⟨before, found', rfl⟩ := Option.map_eq_some_iff.1 found
    have := sound.nonneg name before found'
    unfold Transfer.change
    split
    · next same => subst same; cases source.symm.trans found'; omega
    · split <;> omega
  total := (total_append apart valid.two (by rw [source]; rfl) target).trans sound.total

/-! ## Entries -/

/-- The transfers from and to the account `name`. -/
def involving (done : Done) (name : AccountName) : List Transfer :=
  done.filter fun transfer => name = transfer.source ∨ name = transfer.target

theorem entries_eq (done : Done) (name : AccountName) : entries done name =
    ((involving done name).zipIdx 1).map fun (transfer, number) => ⟨number, transfer⟩ := rfl

theorem length_entries (done : Done) (name : AccountName) :
    (entries done name).length = (involving done name).length := by
  rw [entries_eq, List.length_map, List.length_zipIdx]

/-- The entry at the position `i`, counted from 0, has the number `i + 1`. -/
theorem getElem?_entries (done : Done) (name : AccountName) (i : Nat) :
    (entries done name)[i]? = (involving done name)[i]?.map fun transfer => ⟨i + 1, transfer⟩ := by
  rw [entries_eq, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.add_comm 1 i]
  rfl

theorem involving_append (done more : Done) (name : AccountName) :
    involving (done ++ more) name = involving done name ++ involving more name := by
  unfold involving; rw [List.filter_append]

theorem mem_entries {done : Done} {name : AccountName} {entry : Entry}
    (mem : entry ∈ entries done name) : entry.transfer ∈ done ∧
      (name = entry.transfer.source ∨ name = entry.transfer.target) := by
  obtain ⟨i, here⟩ := List.mem_iff_getElem?.1 mem
  rw [getElem?_entries, Option.map_eq_some_iff] at here
  obtain ⟨transfer, here, rfl⟩ := here
  have := List.mem_filter.1 (List.mem_of_getElem? here)
  exact ⟨this.1, by simpa using this.2⟩

theorem exists_entry {done : Done} {name : AccountName} {transfer : Transfer} (mem : transfer ∈ done)
    (involved : name = transfer.source ∨ name = transfer.target) :
    ∃ entry ∈ entries done name, entry.transfer = transfer := by
  obtain ⟨i, here⟩ := List.mem_iff_getElem?.1
    (List.mem_filter.2 ⟨mem, decide_eq_true involved⟩ : transfer ∈ involving done name)
  exact ⟨⟨i + 1, transfer⟩, List.mem_of_getElem? (i := i) (by
    rw [getElem?_entries, show (involving done name)[i]? = some transfer from here]; rfl), rfl⟩

/-- The entries stay, with their numbers, and new ones come after them. -/
theorem entries_prefix {done later : Done} (sofar : done <+: later) (name : AccountName) :
    entries done name <+: entries later name := by
  obtain ⟨more, rfl⟩ := sofar
  rw [entries_eq, entries_eq, involving_append, List.zipIdx_append, List.map_append]
  exact List.prefix_append _ _

/-- The entries after the entry `after` are what is left without the first `after`. -/
theorem filter_entries (done : Done) (name : AccountName) (after : Nat) :
    ((entries done name).filter fun entry => after < entry.number) =
      (entries done name).drop after := by
  rw [entries_eq]
  have from_start (list : List Transfer) (start : Nat) :
      (((list.zipIdx start).map fun (transfer, number) => (⟨number, transfer⟩ : Entry)).filter
        fun entry => after < entry.number) =
      ((list.zipIdx start).map fun (transfer, number) => (⟨number, transfer⟩ : Entry)).drop
        (after + 1 - start) := by
    induction list generalizing start with
    | nil => simp
    | cons transfer list ih =>
      rw [List.zipIdx_cons, List.map_cons, List.filter_cons, ih]
      by_cases h : after < start
      · rw [ite_eq_left (by simpa using h), show after + 1 - start = 0 by omega,
          show after + 1 - (start + 1) = 0 by omega]; rfl
      · rw [ite_eq_right (by simpa using h), show after + 1 - start = (after + 1 - (start + 1)) + 1 by omega]
        rfl
  exact from_start _ 1

theorem page_of_entries (page : Page) (done : Done) (name : AccountName) :
    page.of Entry.number (entries done name) = ((entries done name).drop page.after).take page.limit := by
  unfold Page.of; rw [filter_entries]

/-- The entries of an account add up to what has changed in its balance. -/
theorem balance_eq_entries {accounts : Accounts} {first : Nat} {name : AccountName}
    (isAccount : accounts.lookup name = some first) (done : Done) :
    balance accounts done name =
      some (first + ((entries done name).map fun entry => entry.transfer.change name).sum) := by
  have only : ((entries done name).map fun entry => entry.transfer.change name) =
      (involving done name).map fun transfer => transfer.change name := by
    rw [entries_eq, List.map_map]
    exact (List.map_map (f := Prod.fst) (g := fun transfer : Transfer => transfer.change name)).symm.trans
      (by rw [List.zipIdx_map_fst])
  unfold balance
  rw [isAccount, Option.map_some, only]
  refine congrArg (fun sum : Int => some ((first : Int) + sum)) ?_
  clear only
  induction done with
  | nil => rfl
  | cons transfer done ih =>
    unfold involving at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    split
    · rw [List.map_cons, List.sum_cons]
    · next other =>
      have other : ¬ (name = transfer.source ∨ name = transfer.target) := by simpa using other
      rw [change_other (fun same => other (.inl same)) fun same => other (.inr same)]; omega

end Wandler.Ledger
