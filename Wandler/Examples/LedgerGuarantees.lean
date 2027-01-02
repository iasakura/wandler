/-
What clients of `cmd/ledger` can rely on, in every execution of any number of its processes that use one
database, which may crash and start again at any time.

This file is for readers who want to know what was proved. Each theorem speaks only of requests and of
answers that clients see. Its words are defined in the first section of `Wandler/Examples/LedgerHistory.lean`,
and the JSON texts in `Wandler/Examples/Ledger.lean`.

What the theorems assume:

* `execution`: clients and the program have done what `history` says, by the operational semantics of Go, of
  the network and of the database (`DbNodesExecution`, `Wandler/Kv/Nodes.lean`). `seen history` is the same in
  terms of HTTP: requests that arrived, and responses that left whole, at all nodes together.
* `opens`: when the program first starts, the database has the accounts `accounts`, each with its first
  balance, and no transfer. The accounts have different names, and their balances add up to less than 2^63.
  `opens_example` is such a database.

What the theorems say:

* `money_is_conserved`: the balances of all accounts, read at one moment, always add up to the same.
* `balances_are_not_negative`: no answer shows a negative balance.
* `done_transfers_stay`: once a client was told that a transfer is done, every list of the entries of its
  two accounts that is begun later has it, whichever nodes answer, and whatever crashed in between.
* `entries_were_asked`: every entry of a list is a transfer that a client asked for, with the same ID,
  accounts and amount.
* `entries_are_once`: a list has the entries without gaps, and no transfer ID twice.
* `entries_explain_the_balance`: the first balance and the amounts of all entries add up to the balance that
  the last page of the list shows, also if transfers happened while the client read the pages.
* `one_id_is_one_transfer`: two `PUT` requests with the same ID are both told "done" only if they ask for the
  same transfer, which then is done once (`entries_are_once`).

What they do not say: that a request is answered, or answered with 200. A server may answer 503 at any time.
Who may ask for what is not part of this application: there is no authentication.
-/
module

public import Wandler.Examples.LedgerHistory
public import Wandler.Examples.LedgerServer

@[expose] public section

noncomputable section

namespace Wandler.Ledger

open Perennial
open Perennial.github_com.iasakura.wandler.cmd.ledger (program Assumptions nodes_serves)

/-- What clients see of the events `history` of the network: requests and responses. -/
def seen (history : List NetEvent) : List Event := httpOf Limits.default history

/-- A database in which alice has 100 and bob has 50. -/
theorem opens_example : Opens [(ascii "alice", 100), (ascii "bob", 50)]
    (<[(ascii "accounts", ascii "alice") := ascii "100 0"]>
      (<[(ascii "accounts", ascii "bob") := ascii "50 0"]> ∅)) where
  apart := by unfold Accounts.Apart; decide
  named := by decide
  fits := by decide
  account name := by
    have apart : ascii "alice" ≠ ascii "bob" := by decide
    have rows : accountRow 100 0 = ascii "100 0" ∧ accountRow 50 0 = ascii "50 0" := by
      unfold accountRow
      rw [ofNat_step 100 (by decide), ofNat_step (100 / 10) (by decide), ofNat_step 50 (by decide),
        show 100 / 10 / 10 = 1 from rfl, show 100 / 10 % 10 = 0 from rfl, show 50 / 10 = 5 from rfl,
        ← digit_eq 0 (by decide), ← digit_eq 1 (by decide), ← digit_eq 5 (by decide)]
      decide
    simp only [GMap.lookup_insert_eq_iff, Prod.mk.injEq, _root_.true_and, GMap.lookup_empty,
      List.lookup_cons, List.lookup_nil]
    by_cases isAlice : name = ascii "alice"
    · subst isAlice
      rw [ite_eq_left rfl, beq_self_eq_true, ← rows.1]; rfl
    by_cases isBob : name = ascii "bob"
    · subst isBob
      rw [ite_eq_right apart, ite_eq_left rfl, beq_false_of_ne isAlice, beq_self_eq_true, ← rows.2]
      rfl
    rw [ite_eq_right (Ne.symm isAlice), ite_eq_right (Ne.symm isBob), beq_false_of_ne isAlice,
      beq_false_of_ne isBob]
    rfl
  transfer id := by
    have tables : ascii "accounts" ≠ ascii "transfers" := by decide
    simp [GMap.lookup_insert_eq_iff, tables]
  entry name key := by
    simp [GMap.lookup_insert_eq_iff, Ne.symm (entries_ne_accounts name)]

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExtsCrashInterp

variable [GoGlobalContext] [GoLocalContext] [go.Semantics] [Assumptions]
  {accounts : Accounts} {store : KvStore} {history : List NetEvent} {system : DistCfg}

/-- **Money is conserved.** Every successful answer to `GET /total`, which adds the balances of all accounts
at one moment, is the sum of the first balances. -/
theorem money_is_conserved (execution : DbNodesExecution program store history system)
    (opens : Opens accounts store) {requestId : ReqId} {request : Request} {response : Response}
    (succeeded : Succeeded (seen history) requestId request response) (isTotal : IsTotal request) :
    Says response (totalJson (allMoney accounts)) :=
  total_stays opens.apart (nodes_serves execution opens) succeeded isTotal

/-- **Balances are not negative**, and none is more than all the money. -/
theorem balances_are_not_negative (execution : DbNodesExecution program store history system)
    (opens : Opens accounts store) {requestId : ReqId} {request : Request} {response : Response}
    {name : AccountName} (succeeded : Succeeded (seen history) requestId request response)
    (isBalance : IsBalance request name) :
    ∃ has : Int, Says response (balanceJson has) ∧ 0 ≤ has ∧ has ≤ allMoney accounts :=
  balance_not_negative opens.apart (nodes_serves execution opens) succeeded isBalance

/-- Every successful answer to `GET /accounts/NAME/entries` is a page, and the balance on it is not
negative either. -/
theorem answers_are_pages (execution : DbNodesExecution program store history system)
    (opens : Opens accounts store) {requestId : ReqId} {request : Request} {response : Response}
    {name : AccountName} (succeeded : Succeeded (seen history) requestId request response)
    (isEntries : IsEntries request name) :
    ∃ (page : Page) (has : Int) (listed : List Entry),
      GotPage (seen history) name requestId page has listed ∧ 0 ≤ has ∧ has ≤ allMoney accounts :=
  entries_are_page opens.apart (nodes_serves execution opens) succeeded isEntries

/-- **What was done stays.** A client was told that `transfer` is done. Later a client, the same or another,
began to read all entries of one of its two accounts. Then the transfer is among them. -/
theorem done_transfers_stay (execution : DbNodesExecution program store history system)
    (opens : Opens accounts store) {putId firstId : ReqId} {transfer : Transfer} {name : AccountName}
    {has : Int} {listed : List Entry} (told : ToldDone (seen history) putId transfer)
    (isLater : ArrivesAfter (seen history) firstId putId)
    (involved : name = transfer.source ∨ name = transfer.target)
    (got : GotAll (seen history) name firstId 0 has listed) :
    ∃ entry ∈ listed, entry.transfer = transfer :=
  done_is_listed opens.apart (nodes_serves execution opens) told isLater involved got

/-- **Nothing is made up.** Every entry that a client reads is a transfer from or to the account, and a
request that asks for just this transfer has arrived. -/
theorem entries_were_asked (execution : DbNodesExecution program store history system)
    (opens : Opens accounts store) {firstId : ReqId} {name : AccountName} {after : Nat} {has : Int}
    {listed : List Entry} (got : GotAll (seen history) name firstId after has listed) {entry : Entry}
    (mem : entry ∈ listed) :
    (name = entry.transfer.source ∨ name = entry.transfer.target) ∧
      ∃ (putId : ReqId) (put : Request),
        .req putId put ∈ seen history ∧ IsTransfer put entry.transfer :=
  listed_was_asked opens.apart (nodes_serves execution opens) got mem

/-- **Each ID is there once.** The entries that a client reads have the numbers `after + 1`, `after + 2` and
so on, and no two of them have one transfer ID. -/
theorem entries_are_once (execution : DbNodesExecution program store history system)
    (opens : Opens accounts store) {firstId : ReqId} {name : AccountName} {after : Nat} {has : Int}
    {listed : List Entry} (got : GotAll (seen history) name firstId after has listed) :
    listed.map Entry.number = List.range' (after + 1) listed.length ∧
      listed.Pairwise fun entry later => entry.transfer.id ≠ later.transfer.id :=
  listed_once opens.apart (nodes_serves execution opens) got

/-- **The entries explain the balance.** The first balance of the account, plus what each entry of the whole
list adds or takes away (`Transfer.change`), is the balance on the last page. -/
theorem entries_explain_the_balance (execution : DbNodesExecution program store history system)
    (opens : Opens accounts store) {firstId : ReqId} {name : AccountName} {has : Int}
    {listed : List Entry} (got : GotAll (seen history) name firstId 0 has listed) :
    ∃ first : Nat, (name, first) ∈ accounts ∧
      has = first + (listed.map fun entry => entry.transfer.change name).sum :=
  entries_add_up opens.apart (nodes_serves execution opens) got

/-- **One ID is one transfer.** If clients were told that two transfers with the same ID are done, they are
the same transfer. So a client that got no answer can send the `PUT` again. -/
theorem one_id_is_one_transfer (execution : DbNodesExecution program store history system)
    (opens : Opens accounts store) {putId otherId : ReqId} {transfer other : Transfer}
    (told : ToldDone (seen history) putId transfer) (told' : ToldDone (seen history) otherId other)
    (same : transfer.id = other.id) : transfer = other :=
  one_transfer opens.apart (nodes_serves execution opens) told told' same

end executions

end Wandler.Ledger
