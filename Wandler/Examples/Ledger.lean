/-
The model of an example application: accounts, and transfers of money between them.

    PUT /transfers/ID             does a transfer: {"from": "alice", "to": "bob", "amount": 5}
    GET /accounts/NAME            the balance: {"balance": 95}
    GET /accounts/NAME/entries?after=N&limit=M
                                  the balance, and the first M transfers from and to the account after
                                  the Nth
    GET /total                    the sum of all balances: {"total": 150}
    GET /health                   200 or 503: whether a load balancer should send requests here

The client chooses ID. If it gets no answer, or 503, it sends the same `PUT` again: the same ID is the
same transfer, which is done once.

The state of the model is the list of the transfers that were done, and nothing else. What an account
has (`balance`) and what has happened to it (`entries`) are functions of this list. So they agree by
definition, and that the program, which keeps balances and entries in the database, agrees with them is
what is proved. Each request takes one action, which is one step.

This file is the whole model, and has no proofs. What clients can rely on is stated in
`Wandler/Examples/LedgerGuarantees.lean`.
-/
module

public import Wandler.App.Routes
public import Wandler.Http.Request
public import Wandler.Json.Http

@[expose] public section

noncomputable section

namespace Wandler.Ledger

abbrev AccountName : Type := Bytes
abbrev TransferId : Type := Bytes

/-! ## The state -/

/-- `amount` goes from the account `source` to the account `target`. -/
structure Transfer where
  id : TransferId
  source : AccountName
  target : AccountName
  amount : Nat
deriving DecidableEq

/-- The accounts, each with the balance that it has at first. Nothing opens an account later. -/
abbrev Accounts : Type := List (AccountName × Nat)

/-- The state: the transfers that were done, the oldest first. -/
abbrev Done : Type := List Transfer

/-- How much the transfer changes the balance of the account `name`. -/
def Transfer.change (transfer : Transfer) (name : AccountName) : Int :=
  if name = transfer.source then -transfer.amount
  else if name = transfer.target then transfer.amount
  else 0

/-- The balance of the account `name`, if there is one: what it had at first, and the changes by all
transfers that were done. -/
def balance (accounts : Accounts) (done : Done) (name : AccountName) : Option Int :=
  (accounts.lookup name).map fun first : Nat =>
    first + (done.map fun transfer => transfer.change name).sum

/-- The sum of the balances of all accounts. -/
def total (accounts : Accounts) (done : Done) : Int :=
  (accounts.map fun account => (balance accounts done account.1).getD 0).sum

/-- All the money: the sum of what the accounts have at first. -/
def allMoney (accounts : Accounts) : Int := (accounts.map fun account => (account.2 : Int)).sum

/-- An entry of an account: a transfer from or to it. Its entries are numbered from 1, the oldest
first. -/
structure Entry where
  number : Nat
  transfer : Transfer

/-- The entries of the account `name`. -/
def entries (done : Done) (name : AccountName) : List Entry :=
  ((done.filter fun transfer => name = transfer.source ∨ name = transfer.target).zipIdx 1).map
    fun (transfer, number) => ⟨number, transfer⟩

/-- Some entries of an account: the first `limit` of those after the entry with the number `after`. -/
structure Page where
  after : Nat
  limit : Nat

/-- What is on the page, of the entries `all` of an account. -/
def Page.of (page : Page) (all : List Entry) : List Entry :=
  (all.filter fun entry => page.after < entry.number).take page.limit

/-! ## The actions -/

inductive Action where
  | transfer (transfer : Transfer)
  | balance (name : AccountName)
  | entries (name : AccountName) (page : Page)
  | total
  /-- A load balancer asks whether to send requests here. -/
  | health

inductive Result where
  /-- The transfer is done, now or before. -/
  | done (transfer : Transfer)
  /-- Another transfer with the same ID is done. -/
  | conflict
  /-- There is no such account. -/
  | missing
  /-- The account has less than the amount. -/
  | insufficient
  | balance (has : Int)
  | entries (has : Int) (listed : List Entry)
  | total (sum : Int)
  | healthy
  /-- The database has failed, or the server is about to end. -/
  | unavailable

/-- What the actions do after the transfers `done`. Only a transfer changes the state. Every action may
be `unavailable` at any time, and then nothing has happened. -/
inductive Step (accounts : Accounts) (done : Done) :
    (action : Action) → (result : Result) → (doneAfter : Done) → Prop
  /-- The first `PUT` with this ID, if the source has enough. -/
  | transfer {transfer : Transfer} {has : Int} :
      (∀ other ∈ done, other.id ≠ transfer.id) →
      balance accounts done transfer.source = some has →
      (balance accounts done transfer.target).isSome → transfer.amount ≤ has →
      Step accounts done (.transfer transfer) (.done transfer) (done ++ [transfer])
  /-- The same `PUT` again. -/
  | transferAgain {transfer : Transfer} :
      transfer ∈ done → Step accounts done (.transfer transfer) (.done transfer) done
  | transferConflict {transfer other : Transfer} :
      other ∈ done → other.id = transfer.id → other ≠ transfer →
      Step accounts done (.transfer transfer) .conflict done
  | transferMissing {transfer : Transfer} :
      balance accounts done transfer.source = none ∨ balance accounts done transfer.target = none →
      Step accounts done (.transfer transfer) .missing done
  | transferInsufficient {transfer : Transfer} {has : Int} :
      balance accounts done transfer.source = some has → has < transfer.amount →
      Step accounts done (.transfer transfer) .insufficient done
  | balance {name : AccountName} {has : Int} :
      balance accounts done name = some has → Step accounts done (.balance name) (.balance has) done
  | balanceMissing {name : AccountName} :
      balance accounts done name = none → Step accounts done (.balance name) .missing done
  /-- The balance and the entries are those of one moment. -/
  | entries {name : AccountName} {page : Page} {has : Int} :
      balance accounts done name = some has →
      Step accounts done (.entries name page) (.entries has (page.of (entries done name))) done
  | entriesMissing {name : AccountName} {page : Page} :
      balance accounts done name = none → Step accounts done (.entries name page) .missing done
  | total : Step accounts done .total (.total (total accounts done)) done
  | health : Step accounts done .health .healthy done
  | unavailable {action : Action} : Step accounts done action .unavailable done

/-! ## The responses -/

/-- `{"id": …, "from": …, "to": …, "amount": …}` -/
def Transfer.toJson (transfer : Transfer) : Json :=
  .object [(ascii "id", .string transfer.id), (ascii "from", .string transfer.source),
    (ascii "to", .string transfer.target), (ascii "amount", .int transfer.amount)]

/-- `{"number": …, "transfer": …}` -/
def Entry.toJson (entry : Entry) : Json :=
  .object [(ascii "number", .int entry.number), (ascii "transfer", entry.transfer.toJson)]

/-- `{"balance": …}` -/
def balanceJson (has : Int) : Json := .object [(ascii "balance", .int has)]

/-- `{"balance": …, "entries": […]}` -/
def entriesJson (has : Int) (listed : List Entry) : Json :=
  .object [(ascii "balance", .int has), (ascii "entries", .array (listed.map Entry.toJson))]

/-- `{"total": …}` -/
def totalJson (sum : Int) : Json := .object [(ascii "total", .int sum)]

/-- `{"error": message}` -/
def errorResponse (status : Nat) (message : Bytes) : Response :=
  .json status (.object [(ascii "error", .string message)])

def Result.response : Result → Response
  | .done transfer => .json 200 transfer.toJson
  | .conflict => errorResponse 409 (ascii "another transfer has this ID")
  | .missing => errorResponse 404 (ascii "there is no such account")
  | .insufficient => errorResponse 402 (ascii "the balance is less than the amount")
  | .balance has => .json 200 (balanceJson has)
  | .entries has listed => .json 200 (entriesJson has listed)
  | .total sum => .json 200 (totalJson sum)
  | .healthy => .json 200 (.object [(ascii "healthy", .bool true)])
  | .unavailable => errorResponse 503 (ascii "try again")

def badTransfer : Response :=
  errorResponse 400 (ascii "the body must be a JSON object with from, to and amount")

def badPage : Response :=
  errorResponse 400 (ascii "after and limit must be numbers, and limit from 1 to 1000")

/-! ## What a request does -/

/-- 1 to 64 letters, digits, `-` and `_`: the ID of a transfer, or the name of an account. -/
def IsName (name : Bytes) : Prop :=
  1 ≤ name.length ∧ name.length ≤ 64 ∧
    ∀ byte ∈ name, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_"

instance (name : Bytes) : Decidable (IsName name) := by unfold IsName; infer_instance

/-- The transfer with this ID that the body of the request describes: a JSON object with two different
names as `from` and `to`, and as `amount` an integer from 1 on that fits into 64 bits. Other members do
not matter. -/
def transferOf? (id : TransferId) (request : Request) : Option Transfer := do
  let json ← request.json
  let source ← (json.get (ascii "from")).string?
  let target ← (json.get (ascii "to")).string?
  let amount ← (json.get (ascii "amount")).int64?
  if IsName id ∧ IsName source ∧ IsName target ∧ source ≠ target ∧ 1 ≤ amount then
    some ⟨id, source, target, amount.toNat⟩
  else none

/-- The value of the parameter `name`, a number up to `max`, or `otherwise` if the client has not sent
it. A parameter that was sent twice has no value. -/
def numberOf (params : List Param) (name : Bytes) (otherwise max : Nat) : Option Nat :=
  match Param.values params name with
  | [] => some otherwise
  | [digits] => (Bytes.toNat? digits).filter (· ≤ max)
  | _ => none

/-- What `?after=N&limit=M` asks for, if it asks for a page. Without `after` the page begins with the first
entry. `limit` is a number from 1 to 1000, and 100 if it was not sent. -/
def pageOf (request : Request) : Option Page := do
  let params ← request.query
  let after ← numberOf params (ascii "after") 0 (10 ^ 16)
  let limit ← numberOf params (ascii "limit") 100 1000
  if 1 ≤ limit then some ⟨after, limit⟩ else none

/-- Act once, and answer with the result. -/
abbrev act (action : Action) : Procedure Action Result :=
  .perform action fun result => .respond result.response

/-- The routes of the ledger, and what each does. -/
def routes : List (Route (RouteProcedure Action Result)) :=
  [ { method := ascii "PUT"
      pattern := [.constant (ascii "transfers"), .named (ascii "id")]
      handler := fun request values =>
        match transferOf? (segmentOf values (ascii "id")) request with
        | some transfer => act (.transfer transfer)
        | none => .respond badTransfer },
    { method := ascii "GET"
      pattern := [.constant (ascii "accounts"), .named (ascii "name")]
      handler := fun _ values => act (.balance (segmentOf values (ascii "name"))) },
    { method := ascii "GET"
      pattern := [.constant (ascii "accounts"), .named (ascii "name"), .constant (ascii "entries")]
      handler := fun request values =>
        match pageOf request with
        | some page => act (.entries (segmentOf values (ascii "name")) page)
        | none => .respond badPage },
    { method := ascii "GET"
      pattern := [.constant (ascii "total")]
      handler := fun _ _ => act .total },
    { method := ascii "GET"
      pattern := [.constant (ascii "health")]
      handler := fun _ _ => act .health } ]

/-- The ledger with these accounts. At first no transfer was done. -/
abbrev app (accounts : Accounts) : App where
  State := Done
  Action := Action
  Result := Result
  initial := []
  step := Step accounts
  procedure := routedProcedure routes

end Wandler.Ledger
