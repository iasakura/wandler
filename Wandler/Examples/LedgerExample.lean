/-
# An example of what clients of examples/ledger see

`exampleNetwork` is what one client sent to `cmd/ledger`, and what it got back, where alice had 100 and bob had 50 at
first (`opens_example`). The hypotheses of the theorems in `Wandler/Examples/LedgerGuarantees.lean` hold of this
history, but the first one: that it is the history of an execution of the program is no theorem. In its place, `example_serves`
says that the model allows it.
-/
module

public import Wandler.App.Example
public import Wandler.Examples.LedgerGuarantees

@[expose] public section

noncomputable section

namespace Wandler.Ledger

open Perennial

/-- The client moves 30 from alice to bob. Then it asks for the entries of bob, for the balance of alice and for the sum
of all balances. -/
def exampleNetwork : List NetEvent :=
  [ .accept exampleConn,
    .recv exampleConn (message
      ["PUT /transfers/t1 HTTP/1.1", "Host: ledger.test", "Content-Type: application/json", "Content-Length: 44"]
      r#"{"from": "alice", "to": "bob", "amount": 30}"#),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 49", "Date: Sat, 02 Jan 2027 02:35:16 GMT", "content-type: application/json"]
      r#"{"id":"t1","from":"alice","to":"bob","amount":30}"#),
    .recv exampleConn (message ["GET /accounts/bob/entries?limit=10 HTTP/1.1", "Host: ledger.test"]),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 100", "Date: Sat, 02 Jan 2027 02:35:16 GMT", "content-type: application/json"]
      r#"{"balance":80,"entries":[{"number":1,"transfer":{"id":"t1","from":"alice","to":"bob","amount":30}}]}"#),
    .recv exampleConn (message ["GET /accounts/alice HTTP/1.1", "Host: ledger.test"]),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 14", "Date: Sat, 02 Jan 2027 02:35:16 GMT", "content-type: application/json"]
      r#"{"balance":70}"#),
    .recv exampleConn (message ["GET /total HTTP/1.1", "Host: ledger.test"]),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 13", "Date: Sat, 02 Jan 2027 02:35:16 GMT", "content-type: application/json"]
      r#"{"total":150}"#) ]

def exampleAccounts : Accounts := [(ascii "alice", 100), (ascii "bob", 50)]

def exampleTransfer : Transfer where
  id := ascii "t1"
  source := ascii "alice"
  target := ascii "bob"
  amount := 30

def putTransfer : Request :=
  sendJson "PUT" "ledger.test" "/transfers/t1" "44" r#"{"from": "alice", "to": "bob", "amount": 30}"#
def getEntries : Request := getFrom "ledger.test" "/accounts/bob/entries?limit=10"
def getBalance : Request := getFrom "ledger.test" "/accounts/alice"
def getTotal : Request := getFrom "ledger.test" "/total"

def saysDone : Response := jsonAnswer r#"{"id":"t1","from":"alice","to":"bob","amount":30}"#
def saysEntries : Response := jsonAnswer
  r#"{"balance":80,"entries":[{"number":1,"transfer":{"id":"t1","from":"alice","to":"bob","amount":30}}]}"#
def saysBalance : Response := jsonAnswer r#"{"balance":70}"#
def saysTotal : Response := jsonAnswer r#"{"total":150}"#

/-- The same as requests and responses. -/
theorem example_seen : seen exampleNetwork =
    [ .req (nthRequest 0) putTransfer, .resp (nthRequest 0) saysDone,
      .req (nthRequest 1) getEntries, .resp (nthRequest 1) saysEntries,
      .req (nthRequest 2) getBalance, .resp (nthRequest 2) saysBalance,
      .req (nthRequest 3) getTotal, .resp (nthRequest 3) saysTotal ] := by
  decide +kernel

theorem putTransfer_isTransfer : IsTransfer putTransfer exampleTransfer := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

theorem getEntries_isEntries : IsEntries getEntries (ascii "bob") := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

theorem getBalance_isBalance : IsBalance getBalance (ascii "alice") := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

theorem getTotal_isTotal : IsTotal getTotal := by
  refine ⟨rfl, ?_⟩; decide +kernel

/-- The answers are those to these results of the model. -/
theorem example_responses :
    (Result.done exampleTransfer).response = saysDone ∧
      (Result.entries 80 [⟨1, exampleTransfer⟩]).response = saysEntries ∧
      (Result.balance 70).response = saysBalance ∧ (Result.total 150).response = saysTotal := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    same_json [Result.response, Transfer.toJson, entriesJson, List.map, Entry.toJson, balanceJson, totalJson,
      exampleTransfer]

/-- The model allows this history. -/
theorem example_serves : Serves exampleAccounts (seen exampleNetwork) := by
  obtain ⟨done, entries, balance, total⟩ := example_responses
  have first : Step exampleAccounts [] (.transfer exampleTransfer) (.done exampleTransfer) [exampleTransfer] :=
    .transfer (has := 100) (by simp) (by decide +kernel) (by decide +kernel) (by decide)
  have second : Step exampleAccounts [exampleTransfer] (.entries (ascii "bob") ⟨0, 10⟩)
      (.entries 80 [⟨1, exampleTransfer⟩]) [exampleTransfer] :=
    .entries (by decide +kernel)
  have asks : pageOf getEntries = some ⟨0, 10⟩ := rfl
  have answers : (app exampleAccounts).Answers [] [(putTransfer, saysDone), (getEntries, saysEntries),
      (getBalance, saysBalance), (getTotal, saysTotal)] [exampleTransfer] := by
    rw [← done, ← entries, ← balance, ← total]
    exact .next (procedure_transfer putTransfer_isTransfer) first
      (.next ((procedure_entries getEntries_isEntries).trans (by rw [asks])) second
        (.next (procedure_balance getBalance_isBalance) (.balance (by decide +kernel))
          (.next (procedure_total getTotal_isTotal) .total .none)))
  have same : wire (inTurn 0 [(putTransfer, saysDone), (getEntries, saysEntries), (getBalance, saysBalance),
      (getTotal, saysTotal)]) = seen exampleNetwork := by decide +kernel
  exact ⟨by decide +kernel, same ▸ answers.producesOnWire⟩

/-- A client was told that the transfer is done. -/
theorem example_told : ToldDone (seen exampleNetwork) (nthRequest 0) exampleTransfer := by
  rw [example_seen]
  exact ⟨putTransfer, saysDone, ⟨by simp, by simp, rfl⟩, putTransfer_isTransfer⟩

/-- Then a client began to read all entries of bob. The first page is the last one, as it has fewer than 10. -/
theorem example_got :
    ArrivesAfter (seen exampleNetwork) (nthRequest 1) (nthRequest 0) ∧
      GotAll (seen exampleNetwork) (ascii "bob") (nthRequest 1) 0 80 [⟨1, exampleTransfer⟩] := by
  rw [example_seen]
  refine ⟨⟨[_], [], _, _, _, rfl⟩, .last (limit := 10) ⟨getEntries, saysEntries, ⟨by simp, by simp, rfl⟩,
    getEntries_isEntries, rfl, ?_⟩ (by decide)⟩
  have valid : ∀ entry ∈ [Entry.mk 1 exampleTransfer], entry.transfer.Valid := by
    intro entry mem; cases List.mem_singleton.1 mem
    exact (valid_of_transferOf putTransfer_isTransfer.2.2).1
  exact says_json (status := 200) (congrArg Response.body example_responses.2.1.symm)
    (entriesJson_wellFormed 80 valid (Json.maxDepth - 4)) rfl

/-- The answers with the balance and with the sum. -/
theorem example_succeeded :
    (Succeeded (seen exampleNetwork) (nthRequest 2) getBalance saysBalance ∧ IsBalance getBalance (ascii "alice")) ∧
      Succeeded (seen exampleNetwork) (nthRequest 3) getTotal saysTotal ∧ IsTotal getTotal := by
  rw [example_seen]
  exact ⟨⟨⟨by simp, by simp, rfl⟩, getBalance_isBalance⟩, ⟨by simp, by simp, rfl⟩, getTotal_isTotal⟩

end Wandler.Ledger
