# Writing and proving a new application

This document says how to make a new application with Wandler and prove theorems about what its clients see. It is
for Go developers. You need to read simple Lean 4 (structures, inductive types, theorems with hypotheses). You do
not need to know Iris, the logic of the proofs about Go code: step 7 says which rule to use for which line of Go.

The example is the ledger: `examples/ledger` moves money between accounts, `cmd/ledger` serves it, and several of
these processes may use one PostgreSQL. Read the files named here beside this text. If your application

* keeps its state in memory and runs as one process, read `examples/stock` and `Wandler/Examples/Stock*.lean` too;
* has users who log in, read [Add a login](#add-a-login), and `examples/docsdb` and `Wandler/Examples/DocsDb*.lean`. If its
  users belong to tenants, read `examples/shop` and `Wandler/Examples/Shop*.lean`;
* answers a browser with pages and forms, read [Answer with pages](#answer-with-pages), and `examples/board` and
  `Wandler/Examples/Board*.lean`;
* asks whether there is *no* row in some range, or gives each client a secret, read `examples/booking` and
  `Wandler/Examples/Booking*.lean`. It is the second application that was made in the way of this document;
* has rows with several columns, or finds rows by something else than their key, read [Rows with columns](#rows-with-columns),
  and `examples/booktable` and `Wandler/Examples/BookTable*.lean`: the bookings again, with tables that PostgreSQL shows
  with their columns;
* asks other servers, starts work by itself, or needs settings, read
  [Ask other servers, and work without a request](#ask-other-servers-and-work-without-a-request), and `examples/relay` and
  `Wandler/Examples/Relay*.lean`. The shop does all of this too, with parts that are older and longer.

* [Begin with a copy](#begin-with-a-copy)
* [The result](#the-result)
* [The files](#the-files)
* [Step 1: say what clients can rely on](#step-1-say-what-clients-can-rely-on)
* [Step 2: write the Go code](#step-2-write-the-go-code)
* [Step 3: translate it](#step-3-translate-it)
* [Step 4: write the model](#step-4-write-the-model)
* [Step 5: prove the theorems about the model](#step-5-prove-the-theorems-about-the-model)
* [Step 6: say what the database holds](#step-6-say-what-the-database-holds)
* [Step 7: prove the handlers](#step-7-prove-the-handlers)
* [Step 8: prove main](#step-8-prove-main)
* [Step 9: connect to every execution](#step-9-connect-to-every-execution)
* [Step 10: check everything](#step-10-check-everything)
* [Add a login](#add-a-login)
* [Ask other servers, and work without a request](#ask-other-servers-and-work-without-a-request)
* [Rows with columns](#rows-with-columns)
* [Answer with pages](#answer-with-pages)
* [Errors and what they mean](#errors-and-what-they-mean)
* [How much work it is](#how-much-work-it-is)

## Begin with a copy

`scripts/new-app.sh` makes an application that runs and is proved. It needs the name, in small letters:

```sh
scripts/new-app.sh orders
go test ./examples/orders
go run ./cmd/orders &                            # the database is in memory
lake build Wandler.Examples.OrdersGuarantees     # seconds, if the rest of Wandler is built
```

It is a copy of `examples/starter`, which keeps one value for each name: `PUT /items/NAME` and `GET /items/NAME`. Its one theorem,
`kept_values_are_read`, says that a value that a client was told is kept is what every later `GET` answers, until another `PUT` for
the name. This holds for any number of processes on one database. The script also adds the application to
`scripts/translate.sh`, `Wandler.lean` and the tests with PostgreSQL in CI, so nothing has to be done for step 3. CI builds
`examples/starter` every time, and makes a copy and builds that too.

For an application that asks another server, works without a request, or reads settings, begin with a copy of `examples/relay`:
`scripts/new-app.sh --service orders`. It is written with `ServiceApp`, and has four theorems about what the other server gets
and what clients are told. [Ask other servers, and work without a request](#ask-other-servers-and-work-without-a-request) says what
is different in it.

Write the sentences of step 1 for your application. Then change the copy in small steps, and prove everything again after each. Read the
steps below when you come to them: they have the reasons, and the rules. The ledger has an example for each:

| Change | In Go | In Lean | In the ledger |
|---|---|---|---|
| 1. What a row has: other fields than `value` | a type, a function that reads it from a request, and a writer and a reader of its row | `Item`, `valueOf?`, `rows`, and a file `…RowsProof.lean` for these functions | `readTransfer`, `row`, `transferIn` |
| 2. A route that reads | a handler with `kv.BeginView` | an action, a result and a step in the model, its route, what the state gives for it (`look`), `wp_…` and `serve…_does` | `balance` |
| 3. A `PUT` that may be refused | read in the transaction before you write, and keep in a variable what became of it | a step for each case. `Commits` for each way through the function | `move`, `transfer` |
| 4. A second table | `kv.Put` to both in one transaction | a constructor of `Table`, its name and its `rows`. `Stores.put` has one more goal, about this table only | `transfers`, `entries/NAME` |
| 5. A list, a page at a time | `input.Page`, `json.ArrayOf`, keys with a fixed count of digits | `page.of`, `KvStore.Holds.page`, `GotPages` | `entries` |
| 6. Theorems about what has happened, such as sums | nothing | the state becomes the list of what was done, and what the database has are functions of it. Facts about them go to `…Facts.lean` | `Done`, `balance`, `LedgerFacts.lean` |

This is the order in which the parts need each other. If you know that you need the last one, do it first: it changes all
proofs. Prove a theorem for clients as soon as the model can say it. `App.Explains.still`
(`Wandler/App/Before.lean`) is for theorems of the form "what this request has done is still so when that one acts".

## The result

At the end there is a theorem such as this one, from `Wandler/Examples/LedgerGuarantees.lean`:

```lean
theorem done_transfers_stay (execution : DbNodesExecution program store history system)
    (opens : Opens accounts store) {putId firstId : ReqId} {transfer : Transfer} {name : AccountName}
    {has : Int} {listed : List Entry} (told : ToldDone (seen history) putId transfer)
    (isLater : ArrivesAfter (seen history) firstId putId)
    (involved : name = transfer.source ∨ name = transfer.target)
    (got : GotAll (seen history) name firstId 0 has listed) :
    ∃ entry ∈ listed, entry.transfer = transfer
```

`program` is the translated `main`. `execution` is any execution of any number of processes of it on one database,
with any number of crashes. `seen history` is the list of the requests that arrived and the responses that left. So
the theorem speaks of the real program and of what clients see, and of nothing between them.

The proof has two halves. Both are about a **model**: a small description of the application in Lean, with a state
and atomic actions on it.

```text
 the theorems about clients
      │   step 5: about every history of the model. Plain Lean, no Go.
 the model
      │   steps 6 to 9: the Go program follows the model. Rules of Iris, no theorem about clients.
 the program
```

Change the model when one half does not work out. Do not change the theorems to fit it.

## The files

| File | What is in it | Step |
|---|---|---|
| `examples/ledger/ledger.go`, `ledger_test.go` | the handlers, and their tests | 2 |
| `cmd/ledger/main.go`, `postgres_test.go` | the program, and a test of two processes | 2, 10 |
| `scripts/translate.sh` | the list of packages to translate: has both | 3 |
| `Wandler/Code/…/ledger.lean`, `Wandler/GeneratedProof/…/ledger.lean` | made by the script: do not edit | 3 |
| `Wandler/Examples/Ledger.lean` | the model, without proofs | 4 |
| `Wandler/Examples/LedgerFacts.lean` | facts about states of the model | 5 |
| `Wandler/Examples/LedgerHistory.lean` | words for what clients see, and the theorems for the model | 5 |
| `Wandler/Examples/LedgerStores.lean` | how a database holds a state | 6 |
| `Wandler/Examples/LedgerRowsProof.lean` | the Go functions that use no database | 7 |
| `Wandler/Examples/LedgerProof.lean` | the handlers and the server | 7 |
| `Wandler/Examples/LedgerServer.lean` | `main`, and every execution | 8, 9 |
| `Wandler/Examples/LedgerGuarantees.lean` | the theorems of step 5, for every execution of the program | 9 |
| `Wandler/Examples/LedgerExample.lean` | a history to which the theorems apply, as bytes | 9 |
| `Wandler.lean` | imports: add the last two files, so that `lake build` and the audit see all of them | 9 |

`…` is `github_com/iasakura/wandler`. A reviewer has to read `Ledger.lean`, the words in `LedgerHistory.lean`, `Opens` in
`LedgerStores.lean`, and `LedgerGuarantees.lean`. Lean checks the rest.

## Step 1: say what clients can rely on

Write the sentences first, in words, and only about requests and responses:

* The sum of all balances never changes.
* No answer shows a negative balance.
* Once a client is told that a transfer is done, it is in every list that is begun later.
* The first balance and the entries of a list add up to the balance.

Then make sure that clients *can* see what the sentences are about. The ledger has `GET /total` for the first sentence,
and a page of entries has the balance of the same moment for the last one.

Write also what you will not promise. The theorems say what an answer means, never that there is one: every request
may get a 503.

## Step 2: write the Go code

The Go code is ordinary, in the part of Go that goose translates. A handler with its data in a database does one of
two things:

* **It reads.** `v := kv.BeginView()`, then `v.Get` and `v.List`, then `if !v.End() { unavailable(w); return }`, and only
  then an answer. All reads of one view see the database at one moment.
* **It changes something.** `retry.DoOrStop(tries, stop, func(t uint64) bool { … })` with `kv.Get`, `kv.GetForUpdate`, `kv.List`
  and `kv.Put` in the function. The function may run several times, so it must set its results anew each time. If nobody knows
  whether the transaction was committed, `DoOrStop` calls `stop`, which ends the process.

Make a request that changes something repeatable. The client of the ledger chooses the ID of a transfer, so it may send a
`PUT` again after a crash.

Do not write again what the library has with a theorem:

| Function | What it does | In the model | Rule |
|---|---|---|---|
| `input.IsName(s)` | 1 to 64 letters, digits, `-` and `_` | `IsName` | `input.wp_IsName` |
| `input.Page(r, most)` | `?after=N&limit=M`, for a list whose items have numbers up to `most` | `Request.page` | `input.wp_Page` |
| `input.TextPage(r)` | `?after=KEY&limit=M`, for a list whose items have texts as keys | `Request.textPage` | `input.wp_TextPage` |
| `input.Number`, `input.Text` | one parameter of a query | `numberOf`, `textOf` | `input.wp_Number`, `input.wp_Text` |
| `json.ArrayOf(n, func(i uint64) json.Value { … })` | the JSON of a list, without a loop | `.array (list.map toJson)` | `json.wp_ArrayOf` |
| `json.RespondError(w, status, message)` | `{"error": message}` | `errorResponse` | `json.wp_RespondError` |
| `json.RespondHealth(w, health)` | the answer to `GET /health` | `healthResponse` | `json.wp_RespondHealth` |
| `serve.Run(New, first)` of `kv/serve` | all that `main` does: flags, the choice of the database, signals, and the server | nothing | `StoredApp.wp_Run` |
| `rows.Put`, `rows.Get`, `rows.ListBy` and the others of `kv/rows` | rows with columns in the tables of `kv`, and their indexes | `Rows.Table.Holds` | see [Rows with columns](#rows-with-columns) |

The definitions for the model are in `Wandler/Http/Input.lean` and `Wandler/Json/Http.lean`. What is on a page of a list is
`page.of key list`.

These habits make the proof short. The first one is needed: no rule in the library fits the other form.

| Write | Not | Why |
|---|---|---|
| use a value only if `ok` is true | `body, _ := json.Body(r)` | the rules say nothing about the value if `ok` is false |
| `for i := uint64(0); i < uint64(len(s)); i++` | `for _, x := range s` | the examples to copy from have this loop |
| `New` makes the server and returns the `*wandler.Mux` with its routes | a server with its own `ServeHTTP` | then the proof is about the functions of the routes only |
| one function for each loop and for each text format | a long handler | each function gets one theorem |
| a writer and a reader for each row format, side by side, or package `kv/rows`, which needs neither | formats in the handlers | they get one lemma: what is written is read |
| numbers in keys with a fixed count of digits | `"1"`, `"10"`, `"2"` | `kv.List` is in the order of the bytes |
| `source`, `target`, `stop` | `from`, `to`, `end`, `open`, `at` | these are words of Lean, and the translation keeps the names |
| `secret.NewToken()` for a text that nobody can guess, and `secret.Digest` of it in the database | the text itself in the database | whoever reads the database could use the text |
| `secret.Hash` of a password, and `secret.Fits` to compare | the password or its `Digest` in the database | a password can be found from its digest by trying |

To find out that there is no row in a range, choose the key so that one row answers the question, and read it in the
transaction that writes. The bookings of a room have their *end* as the key. They do not overlap, so only the first one
that ends after a new one starts can be in its way: `kv.List(t, "calendar/"+room, timeKey(start), 1)`. If another
transaction puts a row there, this one does not commit.

Say in a comment why an addition cannot overflow. The proof will need the reason, and the reason may be an assumption
about the first database, as here: the sum of all balances fits into 64 bits.

Test the package with the database in memory (`store.NewMemory`) and `-race`, also with several goroutines. It is much
cheaper to find a mistake now than in step 7.

`main` only calls `serve.Run`. If your program needs more, such as another flag, write its own `main`. What uses the standard library
goes into functions of their own, which are trusted, as in `kv/serve/serve.go` and `cmd/shop/main.go`.

## Step 3: translate it

`scripts/translate.sh` names `./examples/NAME` and `./cmd/NAME`, and so translates them:

```sh
scripts/translate.sh
lake build Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.ledger
```

A program with trusted functions of its own needs three more files. `kv/serve` is an example:

1. `Wandler/Code/github_com/iasakura/wandler/kv/serve.toml` says what is translated, and names the trusted functions.
2. `Wandler/TrustedCode/github_com/iasakura/wandler/kv/serve.lean` has a model of each of them, such as
   `def waitForSignal.impl : val := λ: <>, #()`. It must allow all that the Go function may do. `configure` returns any
   string, and `halt` runs forever.
3. `Wandler/ManualProof/github_com/iasakura/wandler/kv/serve.lean` only has an import.

Run the script again after every change of the Go code. CI fails if the files in the repository differ from its output.

## Step 4: write the model

`Wandler/Examples/Ledger.lean` has five parts. None has a proof.

1. **The state.** Choose the state that makes the theorems of step 1 easy, not the one that the database has. The state
   of the ledger is the list of the transfers that were done:

   ```lean
   abbrev Done : Type := List Transfer
   ```

   Balances and entries are functions of this list, so that they agree needs no invariant. The database keeps balances, which
   is faster, and step 6 connects the two. A list that only grows also gives the theorems of the form "what was there stays".
2. **The actions and their results**: `inductive Action` and `inductive Result`. An action is what one transaction or one view
   does.
3. **The steps**: `inductive Step (accounts) (done) : Action → Result → Done → Prop`, with one constructor for each case. Let
   every action also have the result `unavailable`, which changes nothing. Without it, step 7 cannot answer 503.
4. **The responses**: a function from results to `Response`, with `Response.json`.
5. **The routes**: a list of `Route`, with the method, the pattern and what to do with a request. Then
   `procedure := routedProcedure routes`.

The application is then

```lean
abbrev app (accounts : Accounts) : App where
  State := Done
  Action := Action
  Result := Result
  initial := []
  step := Step accounts
  procedure := routedProcedure routes
```

Here a request takes one action and answers. A request with several transactions is a `Procedure` with several `perform`, and
other requests act between them.

Give constructors and functions different names, or qualify them. In the namespace of the model the constructor
`Action.balance` and the function `balance` clash in patterns.

## Step 5: prove the theorems about the model

Define the words of your theorems first (`LedgerHistory.lean`, first section): what a request for a balance is, what "a client
was told" means, what it is to read a list page by page. A reviewer reads these definitions, so write them for the reader.
`Succeeded`, `IsBalance` and `Says` can be copied.

Then there are two kinds of proofs.

**Facts about states** (`LedgerFacts.lean`) are about lists and numbers. Put what is true in every state into one structure
(`Sound`), and prove that it holds at first and that each step keeps it.

**From answers to states** (`LedgerHistory.lean`) uses `Wandler/App/Moments.lean`:

| You have | You want | Use |
|---|---|---|
| a history that the model produces | a run of the model that explains it | `App.ProducesOnWire.explained`, which gives `App.Explains` |
| an answer with the status 200 | the state in which its request acted, and the result | `App.Explains.acted` |
| the route of a request answers without an action | its response | `App.Explains.responded` |
| something that all states have | it, for the state of an action | `App.Explains.at_action` |
| request B arrived after the answer to A | B's state comes after A's | `App.Explains.in_order` |
| an entry that is in the state now | the request that put it there | `App.Run.action_follows` |
| the answer to A, and the state in which A acted | the requests that came before this state had arrived before the answer left | `App.Explains.before_answer` in `Wandler/App/Before.lean` |
| an action in the run | what its request is answered | `App.Explains.answer_of_action` in `Wandler/App/Before.lean` |
| a part of the state | it is still there later | `App.Run.prefix_follows` |

For a client that reads a list page by page, say what one page is (`GotPage`), and define `GotAll` with `GotPages` of
`Wandler/App/Pages.lean`. Then theorems about one page give theorems about all pages together: `GotPages.in_order` and `GotPages.has`
for a list with keys in an order, which may also change, and `GotPages.of_growing` for a list that only grows at its end.

`json_wellFormed [totalJson]` proves that a value of yours is a JSON text (`Wandler/Json/Automation.lean`). If an answer has a text
that a client has sent, you need that it is UTF-8: `Request.utf8_of_get` in `Wandler/Json/Strings.lean`.

If nobody asked for something, it has not happened: to prove this, say of every state of a run that there is a request for all that
is in it (`Known` and `of_run` in `BookingHistory.lean`).

Try the theorems early. If one is false, the model or the sentence is wrong, and you have not spent time on Go proofs yet.

## Step 6: say what the database holds

`Wandler/Kv/Tables.lean` is made for this step. Name the tables, and give the rows of each as a function of the state
(`LedgerStores.lean`). For tables of package `kv/rows` this step is shorter: see [Rows with columns](#rows-with-columns).

```lean
inductive Table where
  | accounts
  | transfers
  | entries (name : AccountName)

def Table.name : Table → Bytes
  | .accounts => ascii "accounts"
  | .transfers => ascii "transfers"
  | .entries name => ascii "entries/" ++ name

def rows (accounts : Accounts) (done : Done) : Table → List KvRow
  | .accounts => …
  | .transfers => done.map fun transfer => (transfer.id, transfer.row)
  | .entries name => (entries done name).map fun entry => (entryKey entry.number, entry.transfer.row)
```

A row is a pair of a key and a value, and the order of the rows does not matter. Then there are two structures:

* `Stores accounts store done`: the database `store` holds the state `done`. Its field `holds : store.Holds Table.name (rows
  accounts done)` says that the tables have these rows and no others. The other fields are `Sound`, and the limits that the code
  needs, such as `fits : allMoney accounts < 2 ^ 63`.
* `Opens accounts store`: what you ask of the database before the first start. It implies `Stores` for the first state
  (`Opens.stores`). Give an example of such a database (`opens_example`). If there were none, the theorems would say nothing.

Then prove, still without Go:

* what a row that is there says, and what follows if there is none (`Stores.account_some`, `Stores.account_none`, from
  `KvStore.Holds.none` and `KvStore.Holds.isSome`);
* what a page of a table is (`Stores.page`). If the keys are `numberKey` of numbers (`Wandler/Kv/NumberKeys.lean`), and the model
  has the rows in the order of the numbers, this is `KvStore.Holds.page`. `KvStore.Holds.whole` is for a page that has all rows;
* that the writes of each transaction lead to the next state (`Stores.transfer_done`, and `Stores.booked` and `Stores.cancel` in
  `BookingStores.lean`);
* for the actions that only read, which result the model gives in a state (`look`), and that this is a step (`step_look`).

The proof about the writes always begins like this, where `doBook` is what the transaction makes of the database:

```lean
  refine ⟨stores.sound.book valid new free, fun table key value => ?_⟩
  have was := stores.holds table key value
  unfold doBook
  simp only [KvStore.lookup_put Table.name_injective]
  cases table <;> simp only [reduceCtorEq, false_and, ite_false, Table.bookings.injEq, …]
```

Now there is one goal for each table, which has only the writes to this table. If there is none, and the rows are the same, the
goal is `was`. If there is one, use `KvStore.added` for a new key, `KvStore.changed` for any key, and `KvStore.removed` for a
`Delete`. They ask which rows the table has in the next state, which is a fact about the model.

## Step 7: prove the handlers

Each Go function gets one theorem. It has the form

```lean
theorem wp_entryKey (number : w64) (few : uint.nat number ≤ Ledger.maxEntries + 1) :
    {{ (True : IProp GF) }} (App (Val (@! entryKey)) (Val #number))
    {{ RET #(Ledger.entryKey (uint.nat number) : GoString); True }}
```

Before the call stands what it needs, and after it what it returns and what is true then. `∗` between two parts means "and",
for things that only one thread has, such as a variable. `⌜…⌝` is an ordinary proposition.

A proof follows the code. `wp_start` begins it. `wp_auto` runs the code up to the next call, and `wp_apply T` uses the theorem `T`
for that call and then runs on. At the end, `iapply HΦ` gives back what the function returns, and `iframe` matches the parts.
Most proofs are only this. Write them from the top, with `sorry` at the end, and look at the goal: it shows the code that is left.

| Go | Rule |
|---|---|
| a call of your own function `f` | `wp_apply wp_f` |
| `if`, `switch` | `wp_if_destruct` for both cases, or `cases` on a `Bool` and then `wp_auto`. If only one case is possible, `wp_if`, or `wp_if h` with a proof of the condition or of its negation |
| a `for` loop | say what holds before each turn (`ihave HI : …`), then `wp_for HI`; at the end of a turn `wp_for_post` |
| `rows[i]`, `rows[i].Key`, `rows[i].Value` | `kv.wp_rows_index`, `kv.wp_rows_key`, `kv.wp_rows_value`; for other slices `wp_load_slice_index` |
| `append(s, x)`, `[]T{x, y}` | `wp_slice_append`, `wp_slice_literal` |
| `json.Int`, `json.String`, `json.Array`, `json.Object` | `json.wp_Int` and so on, with `json.areMembers_cons` for the members |
| `json.ArrayOf(n, func(i uint64) json.Value { … })` | `json.wp_ArrayOf _ _ elements R`, where `R` has all that the function reads, also the variables `x_ptr ↦ x` around it. Its proof begins with ``rw [← recv_eq_func_mk BAnon (BNamed "i")]`` and `wp_call` |
| `json.Body(r)`, `json.Respond(w, …)`, `json.RespondError(w, …)` | `json.wp_Body`, `json.wp_Respond`, `json.wp_RespondError` |
| `json.RespondHealth(w, health)` | `json.wp_RespondHealth`, and `StoredApp.take` for the action |
| `input.IsName(s)`, `input.Page(r, most)` | `input.wp_IsName`, `input.wp_Page` |
| `wandler.Lookup`, `r.Query()` | `wandler.wp_Lookup`, `wp_Request_Query` |
| `wandler.Cut`, `FormatUint`, `ParseUint` | `wp_Cut`, `wp_FormatUint`, `wp_ParseUint` |
| `kv.BeginView()` | `StoredApp.wp_BeginView`: the action of the request is taken here |
| `v.Get`, `v.List`, `v.End` | `kv.wp_View_Get`, `kv.wp_View_List`, `kv.wp_View_End` |
| `retry.DoOrStop(tries, stop, f)`, `retry.Do(tries, f)` | `StoredApp.wp_DoOrStop`, `StoredApp.wp_Do`: the action is taken when the transaction commits |
| `kv.Get`, `kv.GetForUpdate` | `StoredApp.wp_Get`, `StoredApp.wp_GetForUpdate` |
| `kv.List` | `StoredApp.wp_List`. In Lean the function is `kv.List'` |
| `kv.Put`, `kv.Delete` | `kv.wp_Put`, `kv.wp_Delete` |
| `secret.Digest(s)`, `secret.Fits(s, p)`, `secret.Hash(p)`, `secret.NewToken()` | `secret.wp_Digest`, `secret.wp_Fits`, `secret.wp_Hash`, `secret.wp_NewToken` |
| `len(s)` of a string | `wp_string_len` |
| an answer that needs nothing of the database | `StoredApp.take`, with a result that fits every state |
| all calls `m.Handle(…)` of `New` | `wp_add_routes` |
| all calls `m.Handle(…)` and `m.HandleUpload(…)` of an `UploadMux` | `wp_add_upload_routes` |
| `body.Read()` in a function that was added with `HandleUpload` | the hypothesis `canRead` of its specification: see `wp_count` in `Wandler/Examples/CountsProof.lean` |
| `health.Serving()` | `wandler.wp_Health_Serving` |

One structure connects the code with the model. It is all that the library has to know of an application which has its state in a
database and answers each request after one action (`StoredApp`, `Wandler/App/Stored.lean`):

```lean
abbrev stored (accounts : Accounts) : StoredApp where
  app := app accounts
  Stores := Stores accounts
  response _ result := result.response
  response_valid _ result := by cases result <;> exact Response.json_valid (by omega) (by omega)
  unavailable := .unavailable
  refuses _ _ := .unavailable
```

For an application `S` of this kind:

* `S.Answers names package w action call` is the specification of a function that answers a request with `w`, after the action `action`.
* `S.inDatabase names` says that the database always holds the state of the model. It can be used any number of times.
* `S.left names requestId action` is what the request has still to do, and `S.acted names requestId action result` what is left when it has
  acted: the response for `result`. The rules for `BeginView` and `Do` lead from the first to the second. If the database failed, the
  result is `unavailable`. `stored_answer S action result` ends the proof when this response is written.
* `S.Commits txn action result` is what you prove of a transaction: wherever its reads are still right, the model can take `action`
  with `result`, and `Stores` holds after its writes. This is an ordinary proposition. Its proof uses step 6, `KvTxn.current_read` for
  what was read, `KvTxn.current_list` for a page, and `KvTxn.apply_put` for what is written (`wp_move`, and `wp_enter` for a page).

What a transaction has read is known to be right only if it commits, and you prove that in `S.Commits`, after the code. So a function
that it calls with such a value needs a theorem for every value, such as `wp_timeKey_of_any`: "if the number is a time, the result is
its key".

If a request of yours takes several actions, or has a response that needs more than the action and the result, use the rules below
`StoredApp`: `kv.wp_BeginView`, `kv.retry.wp_Do` and `App.refuse`. The handlers of the shop do so.

The order that worked for the ledger:

1. the functions without the database (`LedgerRowsProof.lean`), after the line `package_initialization pkg_id.….NAME`, which proves the
   initialization of your package from its imports;
2. `isServer`, which says what the fields of the server are;
3. the reading handlers, each with `StoredApp.wp_BeginView`;
4. the function that builds the transaction (`wp_move`), and then the handler around `retry.DoOrStop` (`wp_transfer`);
5. for each route, `serveX_does`, which begins with `wp_route`;
6. `wp_New`, with the list of these theorems: `New` returns a handler that follows the model (`App.serves`).

Check one file at a time. This takes seconds, a build of everything takes much longer:

```sh
lake env lean Wandler/Examples/LedgerProof.lean
lake build Wandler.Examples.LedgerProof      # needed before another file can import it
```

## Step 8: prove main

The copy has this already, in `…Server.lean`:

* `package_initialization pkg_id.….cmd.NAME`;
* `wp_main`, which uses `StoredApp.wp_Run` and `wp_New`;
* `program`, which is `goProgram initialize' main`: what Go runs.

For a `main` of your own, read `Wandler/Proof/KvServe.lean`. It has a theorem for each trusted function, and `wp_Run`, which uses
`wp_Listen`, `wp_fork` for `go`, and `App.wp_Serve`.

## Step 9: connect to every execution

The machine, which is the definition of an execution, depends on what the program uses:

| The program uses | Execution | Theorem that connects | Example |
|---|---|---|---|
| no database | `Execution` | `App.adequacy`, or `App.adequacy_all` with `ServeAll` | `StockServer.lean` |
| a database, one process with crashes | `DbCrashExecution` | `App.adequacy_database_crash` | `DocsDbServer.lean` |
| a database, several processes with crashes | `DbNodesExecution` | `StoredApp.nodes_serve`, `nodes_parts` and `nodes_safe`, or `App.adequacy_database_nodes` | `LedgerServer.lean` |
| the same, and `ServeUploads` or `ServeAllUploads` for bodies that are read while they arrive | `DbNodesExecution` | `StoredApp.uploads_serve` and `uploads_safe`, or `StoredApp.uploadsAll_serve` and `uploadsAll_safe` with `ServeAllUploads` | `CountsServer.lean` |
| also other servers, settings or dates | `ServiceExecution` | those of `Wandler/Service/` | `ShopNodes.lean` |

The machines with a database also have the functions of package `secret` and the clocks. A program that uses package `secret` needs
`dbExts_hasSecret` among the local instances, and its proofs `[HasExt secretExt]` (`BookingServer.lean`). One that uses package
`clock` needs `dbExts_hasClock` and `dbExts_hasReflect` (`DocsDbServer.lean`).

In `LedgerServer.lean`, `runs` says that one process follows the application (`StoredApp.IsRunBy`). It follows from `wp_main`. Then
`nodes_serves` takes `runs` and `Opens.stores`, and gives the history that clients see. `nodes_safe` says that no thread panics.

Then write `LedgerGuarantees.lean`: each theorem of step 5 again, for an `execution` and a database that `Opens`. Each proof is one
line. Explain each theorem in words, and say at the top of the file what the theorems assume and what they do not say. Add the file to
`Wandler.lean`.

Last, show that the theorems are about something. `LedgerExample.lean` has the bytes of a few requests to the running program and
of their answers, which are all 200. It proves that the model allows them (`example_serves`), and that the hypotheses of the theorems
hold, such as `ToldDone` and `GotAll`. If a hypothesis has a mistake, so that it never holds, this is where you see it. Most of the
proofs are `decide +kernel`; `Wandler/App/Example.lean` has the rest (`message`, `App.Answers`, `same_json`).

## Step 10: check everything

```sh
lake build Wandler model                       # all proofs
lake env lean Tools/Audit.lean                 # no sorry, and no axioms but those of Lean
lake env lean Tools/Overlap.lean               # no two rules about the translated code contradict each other
scripts/translate.sh && git status --short     # no difference after a commit
test -z "$(gofmt -l examples cmd)"
go vet ./examples/... ./cmd/...
WANDLER_MODEL=$PWD/.lake/build/bin/model go test -race ./examples/... ./cmd/...
```

Then start the program and send it requests with `curl`. The theorems do not say that it answers.

If it uses a database, run two processes on a real PostgreSQL too. The theorems trust the code in `kv/store`, and a test is the
only check of it. `cmd/ledger/postgres_test.go` kills the processes and cuts their connections to the database while clients send
requests, and checks the sentences of step 1 on the answers. Package `internal/nodes` has what such tests need, and the copy has a
small one. `scripts/demo-ledger.sh` is a shorter version, for people to watch.

In `README.md`, add the theorem to *Status*, the folders to *Layout*, and trusted functions of your own to the paragraphs under
*Limits* that begin with “Trusted”. Add those also to the tables of [trusted.md](trusted.md). How to run several processes is in
[operations.md](operations.md).

## Add a login

Package `account` has users, passwords and sessions, for an application with its state in a database. It is verified, with a model and
theorems that hold in every application that uses it. So you write neither the handlers nor the proofs of a login. `examples/docsdb`
uses it: read `docsdb.go` and `Wandler/Examples/DocsDbModel.lean` beside this section.

### In Go

`New` of your application gets the accounts, and adds the routes that it wants:

```go
func New(accounts *account.Accounts, stop func()) *wandler.Mux {
	m := wandler.NewMux()
	s := &server{stop: stop}
	m.Handle("POST", "/users/{user}", accounts.ServeRegister)
	m.Handle("POST", "/login/{user}", accounts.ServeLogin)
	m.Handle("POST", "/logout", accounts.ServeLogout)
	m.Handle("POST", "/logout-all", accounts.ServeLogoutAll)
	m.Handle("POST", "/password/{user}", accounts.ServeChangePassword)
	...
```

`main` makes them with `account.New(lifetime, isSecure, stop)`: how many seconds a session lasts, and whether the cookie is for TLS only,
which it should be if clients come over TLS. Leave out `ServeRegister` if not everybody may be a user. Then the users are rows in the table
`passwords`, whose values are from `secret.Hash` (`go run ./cmd/password` makes one).

A handler asks who has sent the request inside the transaction that does the work, so a logout at another server cannot come in
between:

```go
	token, now := account.Token(r), clock.Unix()
	committed := retry.DoOrStop(tries, s.stop, func(t uint64) bool {
		user, isUser := account.UserOf(t, token, now)
		if !isUser {
			isAllowed = false
			return true
		}
		...
```

In a view it is `account.UserIn(v, token, now)`. Your application must not use the tables `passwords`, `generations`, `sessions` and
`failures` for anything else.

`ServeChangePassword` takes a form with the fields `current` and `new`, and needs no session: who knows the password may change it. The
change ends all sessions of the user, also that of whoever asked for it. So somebody who has got hold of a token loses it, and the
client logs in again with the new password.

After `account.MaxFailures` (10) wrong passwords for one user in `account.Window` (60) seconds, in logins and changes together and at all
servers, `ServeLogin` and `ServeChangePassword` answer 429 until the 60 seconds are over. The right password gets 429 too, as another
answer would tell that it is right. So

* whoever guesses learns about 14,400 passwords of one user in a day at most. That does not save a password that is among the first
  thousands that everybody tries;
* whoever knows a name can keep its user from logging in, by sending 10 wrong passwords in each minute. Sessions go on, and the user can
  log in at most 60 seconds after this stops. Against those who do it from one address, let the proxy limit the address
  ([operations.md](operations.md#logins-take-cpu-time)).

A wrong password costs one write to the database, and a right one none. Names that nobody has are not counted.

### In the model

The state of your model has the accounts, and its actions, results and steps those of the accounts (`Wandler/Account/Model.lean`):

```lean
structure State where
  accounts : Account.State
  ...

inductive Action where
  | account (action : Account.Action)
  ...

inductive Result where
  | account (result : Account.Result)
  ...

inductive Step (lifetime : Nat) : State → Action → Result → State → Prop where
  | account {state : State} {action : Account.Action} {result : Account.Result} {after : Account.State}
      (step : Account.Step lifetime state.accounts action result after) :
      Step lifetime state (.account action) (.account result) { state with accounts := after }
  ...
```

`state.accounts.userAt token now = some user` says that the token is that of a session of `user` which is not over at `now`. A step that
only a user may take has this as a hypothesis, for some `now`: the model lets the server read any time from its clock. Look at
`MayRead` and at the steps `expired` and `denied` of the documents.

Then prove `App.HasAccounts`, which says where your model has the accounts, and that only `account` and `expired` change them. It is one
look at each step (`DocsDb.hasAccounts`). In return these theorems hold in every run of your application, whatever else it does:

| Theorem | It says |
|---|---|
| `App.HasAccounts.logged_in` | whoever is taken for a user has a token from a login as this user, with a password that fits the text in the database. By the clocks of the servers, less than `lifetime` seconds have passed since. Or the session was there at the start |
| `App.HasAccounts.text_from` | the text in the database is that of the start, or of the registration of this user, or of a change of the password |
| `App.HasAccounts.changed_by_owner` | the text of a user stays until somebody changes the password who has sent one that fits this text |
| `App.HasAccounts.login_after_change` | a login after a change of the password needs one that fits the text of the new password, or of a later change. So the old one is of no use, unless one text fits both |
| `App.HasAccounts.registered_once` | nobody can register a name that somebody else has registered |
| `App.HasAccounts.no_user_after_logout` | after a logout the token is that of no user |
| `App.HasAccounts.no_user_after_logoutAll` | after a logout from all sessions, so are all tokens which the user had until then |
| `App.HasAccounts.no_user_after_change` | so it is after a change of the password |

What your clients can rely on follows from them, as in `document_needs_login` and `no_get_after_logout`
(`Wandler/Examples/DocsDbHistory.lean`).

### In the database and in the proofs of the handlers

* `Stores` of your application contains `accounts : Account.Stores store state.accounts`. Each other table has a theorem that its name is
  not one of `Account.tables` (`DocsDb.readers_other`). A transaction that writes only to your tables leaves the accounts as they are
  (`Account.Stores.congr`), and one of package `account` leaves your tables as they are (`Account.apply_others`).
* `StoredApp.HasAccounts` adds to `App.HasAccounts` that a transaction on the accounts is an action of your application, and that its
  response is that of package `account` (`hasAccounts` in `DocsDbProof.lean`).
* For the five routes, `wp_New` uses `account.ServeRegister_does`, `ServeLogin_does`, `ServeLogout_does`, `ServeLogoutAll_does` and
  `ServeChangePassword_does`, as it uses the theorems of your own handlers.

| Go | Lean |
|---|---|
| `account.New(lifetime, isSecure, stop)` | `account.wp_New` |
| `account.Token(r)` | `account.wp_Token`. The token is `Account.tokenOf request` |
| `account.UserOf(t, token, now)` | `account.wp_UserOf`. It gives `Account.FindsUser`, which says what follows from the answer if the transaction commits |
| `account.UserIn(v, token, now)` | `account.wp_UserIn` |
| `clock.Unix()` | `clock.wp_Unix`: any number |

The proofs need `[HasExt secretExt]`, `[ExtSemantics clockExt]`, `[ClockSemOk]` and `[HasExt clockExt]`. The line
`package_initialization` also needs `[HasExt reflectExt]`, so give it a section of its own.

### What you do not get

No theorem says that nobody can guess a token, or that only the right password fits the text in the database: `secret/` is trusted for
that (`docs/trusted.md`). The model has the result `limited`, which changes nothing, and does not say when the server gives it: that it
comes after too many wrong passwords is only tested. There is no function for a user who has forgotten the password: somebody who may
write to the database puts a new text into the table `passwords` (`go run ./cmd/password` makes one), and adds 1 to the row of the user
in `generations`, or writes `1` if there is none, which ends the sessions.

## Ask other servers, and work without a request

`StoredApp` is for an application that answers each request after one action on its database. `ServiceApp`
(`Wandler/App/Service.lean`) is for one that also

* asks other servers over HTTP (`wandler.Ask`), in a request or in a job;
* does work that no request waits for, in threads of its own (jobs);
* reads settings that its model depends on (`settings.Get`);
* reads the computer's date (`clock.Unix`) or waits (`clock.Sleep`), writes to the log (`observe`), or makes tokens (`secret`).

It is one set of rules for all of these, and one theorem about every execution. The example is the relay: `examples/relay` takes
items (`PUT /items/NAME`), keeps them in the database, delivers each to another server (`POST /items/NAME` there), and notes which
ones that server took. What that server did not take is tried again after some time. Read `examples/relay/relay.go` and `Wandler/Examples/Relay*.lean` beside this section.
`scripts/new-app.sh --service NAME` makes a copy of it to begin with. The steps are those of this document. What is different in
each:

### In Go

```go
// in the handler of PUT, after the transaction that takes the item:
if s.line.begin() {
	go func() {
		s.deliver(name)
		s.line.end()
	}()
}

// deliver sends the item with the name to the other server, and notes it as delivered if that server answers 200.
func (s *server) deliver(name string) {
	value := ""
	found := retry.DoOrStop(tries, s.stop, func(t uint64) bool { … kv.Get(t, "items", name) … })
	if !found {
		return
	}
	answer, ok := wandler.Ask(s.target, question(name, value), wandler.AskConfig{Seconds: seconds})
	if !ok {
		return
	}
	if answer.Status != 200 {
		return
	}
	s.line.taken()
	retry.DoOrStop(tries, s.stop, func(t uint64) bool {
		kv.Put(t, "delivered", name, "")
		kv.Delete(t, "waiting", name)
		return true
	})
}

// redeliver delivers the items that wait, again and again, until health.Stop.
func (s *server) redeliver() {
	after := ""
	wait := s.interval
	for s.health.Serving() {
		after = s.deliverNext(after) // the next s.atOnce rows of the table waiting, at the same time
		if after == "" {
			clock.Sleep(s.interval) // the end of the table: begin again
			continue
		}
		if s.line.hasTaken() {
			wait = s.interval
			continue
		}
		clock.Sleep(wait)
		if wait < patience*s.interval {
			wait = 2 * wait
		}
	}
}
```

* A job is a function that is started with `go`. It uses the database only in transactions, as a handler does.
* Nothing starts a job again by itself, neither when the other server is back nor when the process starts again: the program has to
  do it. `New` starts `s.redeliver()` in a thread. It reads with `kv.Begin`, `kv.List` and `kv.Abort`: what it reads is only a hint,
  because `deliver` reads the item again in its own transaction.
* What is left to do has a table of its own, `waiting`. The transaction that takes an item puts its name there, and the one that
  notes the delivery removes it. So the search reads the items that wait, and not all that there are. That no item is forgotten is
  then a fact about the tables, which is proved (`Stores.listed` in `Wandler/Examples/RelayStores.lean`).
* While the other server is down, the number of requests to it must not grow with the number of items. So at most `s.atOnce`
  deliveries run at the same time in `redeliver`, and as many that requests have begun (`s.line.begin`): what is over that waits in
  the table. `redeliver` also waits longer each time, and then goes on with the *next* items: otherwise a few items that the other
  server never takes would hold back all others.
* `clock.Sleep(seconds)` returns after some seconds. Look at `health.Serving()` after it: then the work ends soon after the process
  was asked to end.
* `wandler.Ask` returns `false` if there is no answer: no connection, no response in `Seconds` seconds, or one that is too long.
  The code has to go on without an answer, and the model has to allow that.
* `main` reads the settings before it makes the handler: `target := settings.Get("target")`. `kv/serve.Run` reads the flags of the
  command line itself, so give such a setting in the environment (`TARGET=other:8081 relay`), not as a flag. If a setting is not as
  it has to be, `serve.Fail(message)` ends the program.

### In the model (step 4)

The model is `App.withJobs initial step procedure work` (`Wandler/App/Jobs.lean`). `procedure request` is what a request does, as
before. `work job` is what a job does. Both are of the type `Procedure (CallAction Action) (CallResult Result)`, and are written
with three parts:

| Part | What it does |
|---|---|
| `.act action fun result => …` | one action of the application itself: one transaction. `step` says which results it may have |
| `.askHttp address question fun answer => …` | asks the server at `address`. `answer` is `some response`, or `none`. The procedure has to say what comes after `none` |
| `.respond response`, `.done` | the end: of a request, with its response, and of a job |

```lean
def deliver (target : Bytes) (name : Bytes) : Steps :=
  .act (.pick name) fun
    | .picked value =>
      .askHttp target (question ⟨name, value⟩) fun
        | some response => if response.status = 200 then .act (.mark name) fun _ => .done else .done
        | none => .done
    | _ => .done
```

A job has no answer to give, so what it learns is in the state, or in what it does next. The type `Job` is what a job is started
with: in the relay the name of the item.

**The date.** The model has no time. Read the date in Go (`clock.Unix()`), give it to the action as an argument, such as
`.act (.pick name now)`, and let `step` compare it with what the state holds. `clock.wp_Unix` says that the date may be any number,
so theorems can only say what the server did with the number that it read. Package `account` has the date that a node read in
its model in this way, for sessions that end (`Wandler/Account/Model.lean`). The time that a call may take is `AskConfig.Seconds`: it needs nothing in the model, because a
call may always go on with `none`. `clock.Sleep` needs nothing in the model either: a job may begin at any time, so how long the
program waits before it begins one makes no difference to the proof, and no theorem says anything of it.

### Theorems about the model (step 5)

Between two actions of a job, requests and other jobs act. So a fact such as "every call delivers an item that is there" needs what
each procedure knows at each moment. `App.Run.sound_trace` (`Wandler/App/JobsSound.lean`) does this part. You give

* `inv`: what holds of the trace, the state and the calls, at every moment (`Good` in `Wandler/Examples/RelayFacts.lean`);
* `Ok`: what is to hold of each step where it is taken, such as "a call delivers an item that is there", and "an item is noted as
  delivered when its call has an answer with the status 200";
* `Later`: how the state and the calls only ever change, such as "items stay", so that what a procedure has read stays true.

and you show that a step that is `Ok` keeps `inv`, and that each procedure takes only steps that are `Ok` (`Procedure.Sound`): follow
the procedure with `intro` for each result, as `deliver_sound` does. `Procedure.sound_askHttp` is the rule for `.askHttp`: after it
you know that the call has the answer that the procedure got.

A theorem about what the network carried is then read off `inv`: `App.ProducesWithCalls` says that the connections that the
processes opened carry the calls of the state, one `Exchange` for each (`sends_handed_in`, `told_delivered_was_taken`).

### What you have to prove about Go (step 7)

Make the `ServiceApp`: the model, what the database holds (`Stores`, step 6), the result for "the database has failed", and which
settings the model is for.

```lean
abbrev stored (target : Bytes) : ServiceApp where
  State := State
  Action := Action
  Result := Result
  Job := Bytes
  initial := ⟨[], []⟩
  step := Step
  procedure := routedProcedure routes
  work := deliver target
  Stores := Stores
  unavailable := .unavailable
  refuses _ _ := .unavailable
  configured settings := targetOf settings = target
```

Then there are three kinds of things to show, and no other:

| For each | Show | It says |
|---|---|---|
| route | `S.Answers names package w procedure call` | the function writes one valid response, and does what `procedure` says |
| transaction | `S.Commits txn action result` | for every state that the database holds: the action may have this result, and the database holds the state after it |
| job | `S.Works names Needs job call` | the function does what `work job` says. `Needs` is what it needs of the server, such as `isServer` |

`S.left names actor steps` is what a thread has while it works: `actor` is the request or the job, and `steps` is what is left of
its procedure. Every rule takes it with the next step at the front and gives it back without that step. The rules, each for a
request and for a job:

| Go | Rule | Left before | Left after |
|---|---|---|---|
| `kv.BeginView()` … `v.End()` | `S.wp_BeginView`, then `kv.wp_View_Get`, `kv.wp_View_List` | `.act action next` | `next result`, where the result is a function of what the view sees |
| `retry.DoOrStop(tries, stop, f)` | `S.wp_DoOrStop`, and in `f`: `S.wp_Get`, `S.wp_List`, `kv.wp_Put`, `kv.wp_Delete` | `.act action next` | `next result` with the result that `f` has shown `S.Commits` for, or `next S.unavailable` |
| `wandler.Ask(address, request, config)` | `S.wp_Ask` | `.askHttp address question next` | `next (some response)` with the response, or `next none` |
| an action that changes nothing, such as the answer to `GET /health` | `S.take` | `.act action next` | `next result` |
| `go func() { job }()` | `wp_fork`, then `S.works_any` with the `S.Works` of the job | | |
| `kv.Begin()`, `kv.List(t, …)`, `kv.Abort(t)`: reading without an action, for hints | `kv.wp_Begin`, `S.wp_List`, `kv.wp_Abort` | | |
| the end of a handler | `service_answer S valid` | `.respond response` | |
| `clock.Unix()`, `clock.Sleep(seconds)`, `observe.Event(name)`, `secret.NewToken()` | `clock.wp_Unix`, `clock.wp_Sleep`, `observe.wp_Event`, `secret.wp_NewToken` | the same | the same |

The proof of `deliver` in `Wandler/Examples/RelayProof.lean` (`wp_deliver`) has these in the order of the Go code: `S.wp_DoOrStop`,
`S.wp_Ask`, `S.wp_DoOrStop`. The handler of `PUT` (`wp_put`) ends with `wp_fork` and `S.works_any`. `wp_deliverNext` has the loop
over the rows of a page, with `wp_fork` and `S.works_any` for each and a `sync.WaitGroup` for all, and `wp_redeliver` the loop
around it.

What the database holds (`Stores`, step 6) has two parts in the relay. `holds` is as in the other applications: the tables `items`
and `delivered` have the rows of the state. `listed` is about the table `waiting`, which has nothing that the state does not say: each
item that is not noted as delivered has its name there. It says nothing of other names, so a row that is too much is allowed, and
`deliver` passes over it.

The proofs need `[HasExt dialExt]` beside `[HasExt tcpExt]` and `[HasExt kvExt]`, and the proof of `main` needs
`[HasExt settingsExt]` if it reads settings. A package that imports `clock` needs `[ExtSemantics clockExt] [ClockSemOk]
[HasExt clockExt] [HasExt reflectExt]` for `package_initialization`: put it in a section of its own, as the relay does.

### main and the executions (steps 8 and 9)

`main` is proved with `App.wp_Run` (`Wandler/App/ServiceNodes.lean`) for `serve.Run`. If `main` reads a setting that the model
depends on, its theorem has the hypothesis that the settings of the process are those of the model:

```lean
theorem wp_main (names : JobNames) (target : Bytes) (configured : Relay.targetOf (nodeSettings GF) = target) :
    {{ isPkgInit pkg_id.….cmd.relay ∗ (Relay.app target).httpShared names.calls.app ∗ (Relay.stored target).shared names }}
      main #()
    {{ RET #(); True }}
```

`ServiceApp.wp_goProgram` makes `runs : (Relay.stored target).IsRunBy program` of it. Then every theorem about the executions
begins with one line:

```lean
have ⟨wf, produces⟩ := (stored target).nodes_serve (runs target) opens.stores execution
```

where `execution : ServiceExecution program (targetOf · = target) store history dialed system` is an execution of any number of
processes, each started with settings that name `target`, with crashes and restarts (`Wandler/Service/Machine.lean`). `produces`
says that `seen history` and `exchanges dialed` are of one run of the model. `ServiceApp.nodes_safe` says that no thread has
panicked or is stuck, those of the jobs too. Both files need the instances of this machine:

```lean
attribute [local instance] serviceExts serviceExtsSemantics serviceExtsInterp serviceExts_hasTcp
  serviceExts_hasKv serviceExts_hasDial serviceExts_hasClock serviceExts_hasReflect
  serviceExts_hasSettings serviceExts_hasSecret serviceExtsCrashInterp
```

### What you do not get

* No theorem says that a job ends, or that it is started again after the process has stopped. "At least once" is no theorem:
  `resume` is proved to do nothing wrong, and not to deliver everything.
* A job that has asked another server and then stops leaves a call without an answer in the model. So what was sent may be sent
  again by another job: the other server has to take the same request twice.
* The model has no time: no theorem compares two dates, or says that `Seconds` is kept.
* `ServiceApp` is not `StoredApp` with more fields. An application that needs none of this section is shorter with `StoredApp`,
  and its theorems are about a machine with fewer parts.

## Rows with columns

Package `kv/rows` keeps rows with typed columns in the tables of package `kv`, and indexes of them. With it you write no
function that makes a row into a string, prove nothing about such formats, and keep no second table by hand to find rows
by a column. It is verified, and its theorems hold in every application that uses it. With `store.Postgres`, a table
is an SQL table with these columns, which `psql` and other programs read. `examples/booktable` is the bookings of
`examples/booking` with this package: read `booktable.go` and `Wandler/Examples/BookTableStores.lean` beside this
section. [rows.md](rows.md) has the design, what is trusted, and what must hold when a table changes.

### In Go

`New` makes each table once, and the server keeps them:

```go
type server struct {
	stop     func()
	health   *wandler.Health
	calendar *rows.Table
}

func newCalendar() *rows.Table {
	return rows.NewTable("calendar", []rows.Column{
		{Name: "key", Kind: rows.KindText},
		{Name: "room", Kind: rows.KindText},
		{Name: "id", Kind: rows.KindText},
		{Name: "start", Kind: rows.KindInt},
		{Name: "stop", Kind: rows.KindInt},
		{Name: "name", Kind: rows.KindText},
	}, []uint64{1}) // the column room has an index
}
```

The first column is the key. It is of text, and a table has one row for each key. A row is a `[]rows.Value` with a value
for each column: `rows.Text(s)`, `rows.Number(n)` for an int or a time, `rows.Bool(b)`. Read them as `row[i].Text` and
`row[i].Number`.

| Function | What it does | Round trips |
|---|---|---|
| `rows.Get(t, table, key)`, `rows.GetForUpdate` | the row of a key, and whether there is one | 1 |
| `rows.Put(t, table, row)` | sets the row of its key, in the table and in every index | 0, and 1 if the table has an index |
| `rows.Delete(t, table, key)` | removes the row of a key, from the table and from every index | 0, and 1 if the table has an index |
| `rows.Insert(t, table, row)` | `Put` for a key that has no row | 0 |
| `rows.Remove(t, table, old)` | `Delete` for a row that the caller has | 0 |
| `rows.List(t, table, after, limit)` | a page of the table, in the order of the keys | 1 |
| `rows.ListBy(t, table, column, value, after, limit)` | a page of the rows with `value` in a column that has an index, in the order of the keys | 1 |
| `rows.GetIn`, `rows.ListIn`, `rows.ListByIn` | the same in a view | 1 |
| `rows.Read(table, page[i])` | the row that a row of a page is | 0 |

`Put` and `Delete` read the row that is there if the table has an index, because they have to take it out of the
indexes. `Insert` and `Remove` do not read. They are for a transaction that knows what is there: in the proof you show
that the key has no row, or that the row is the one you give. So there is no way to use them wrongly and have a proof.

Keep in mind:

* To list the rows of a parent in an order, such as the bookings of a room by their end, give the rows the key
  `PARENT/ORDER` and an index on the column of the parent. A page of `ListBy` for the parent is then in that order.
* A transaction puts or deletes a key of a table once. `Put` reads the row as it was before the transaction, so a
  second `Put` of the key would not take the first one out of the indexes. The rule of `Put` asks you to show that
  the transaction has not written the row before.
* With `store.Postgres` a text is UTF-8 without a zero byte, an int is at most 2^63 − 1, a time at most the last second
  of the year 9999, and a bool 0 or 1. A transaction that puts another value never commits, and the client gets 503 each
  time. To answer 400 instead, refuse such input before the transaction, as `readBooking` in `booktable.go` does:
  `_, _, hasZero := wandler.Cut(name, 0)` finds a zero byte, with the rule `wp_Cut` and the lemma `cutByte_eq_none`.
  The model has to refuse it too: `bookingOf?` in `Wandler/Examples/Booking.lean` asks for `0 ∉ name`. A string of a
  JSON body is always UTF-8 (`Request.utf8_of_get`). A segment of the path and a parameter of the query need not be:
  `input.IsName` refuses those, and zero bytes as well.
* The names of a table and of its columns are a lower-case letter, and then lower-case letters, digits and `_`. Do not
  use the name of a table, or a name that begins with it and `/`, for a table of your own in package `kv`.
* Give an index to columns with short values. The value of an indexed column and the key have at most about 1900
  bytes together (`store.MaxKey`): a row with more cannot be put.

### In step 6

Write the table again in Lean, and say which rows it has in a state of the model. There is nothing to prove about
bytes:

```lean
def calendarTable : Rows.Table where
  name := ascii "calendar"
  columns := [⟨ascii "key", .text⟩, ⟨ascii "room", .text⟩, ⟨ascii "id", .text⟩, ⟨ascii "start", .int⟩,
    ⟨ascii "stop", .int⟩, ⟨ascii "name", .text⟩]
  indexes := [1]

theorem calendarTable_valid : calendarTable.Valid := ⟨by decide, by decide, by decide, by decide, by decide⟩

def calendarRow (room : RoomName) (booking : Booking) : Rows.Row :=
  [.text (calendarKey room booking.stop), .text room, .text booking.id, .number booking.start,
    .number booking.stop, .text booking.name]
```

`Stores` then has a field `table.Holds store (the rows of the state)` for each table, where the rows are a list in any
order. `Rows.Table.Holds` says that the table of the database has these rows, and each index the rows with its value.
`Opens` says that the tables of the database which the table uses are empty (`Rows.Table.Has`), and
`Rows.Table.Holds.empty` gives `Holds` of no rows.

| You have | You want | Use |
|---|---|---|
| a `Get` of a key found `text`, and the transaction commits | the row that was returned is a row of the state | `Rows.Table.Holds.found` |
| a `Get` found nothing | no row of the state has the key | `Rows.Table.Holds.missing` |
| two rows of the state with one key | they are the same | `Rows.Table.Holds.unique` |
| a page of `ListBy` or `ListByIn` | it is the page of the rows with the value, given in the order of their keys | `Rows.Table.Holds.pageBy` |
| a page of `List` or `ListIn` | the same for all rows | `Rows.Table.Holds.page` |
| the key and the fields of a row of a page | the row | `Rows.Table.rowOf_fields` |
| `table.Puts row txn after`, from `Put` | `Holds` of `Rows.put row rows` after the transaction | its field `holds` |
| `table.Deletes`, `table.Inserts`, `table.Removes` | the same for `Rows.delete key rows` and `row :: rows` | their field `holds` |
| a write to one table | another table has what it had | the field `others`, with `Rows.Table.Holds.congr` |
| what the transaction had read before a write | it is still what it has read | the field `current` |
| the rows of the new state, in another order or form | `Holds` of them | `Rows.Table.Holds.of_mem` |
| a row that the Go code reads with `row[i].Text` and `row[i].Number` | what these are | `Rows.textAt`, `Rows.numberAt`, and `Rows.numberAt_lt` for a number that is compared with one of the model |
| a row with one value changed | it still fits the table | `Rows.fits_set` |
| a key `PARENT/CHILD` | which parent and child it is of, and the order of the keys of one parent | `Rows.eq_of_slash` or `Rows.pairKey_injective`, and `Rows.pairKey_lt`, with `IsName.no_slash` and `Rows.numberKey_no_slash` |
| a page of an index, where the model has a list of items in the order of a number | the page of the items | `Rows.Table.Holds.pageBy_items` |

A row fits its table (`Rows.Table.Fits`) if each value is of the kind of its column, and a number is below 2^64. The
rules of `Put`, `Insert` and `Remove` ask for that. For a row that is written out as above it is one line.

### In step 7

The rules are in `Wandler/Proof/Rows.lean` and `Wandler/Proof/RowsKnown.lean`. `isTable t table` says that the Go value
at `t` is the Lean table `table`. Put it into `isServer`. A row `row : Rows.Row` is the Go slice of
`row.map goValue`.

| Go | Rule |
|---|---|
| `rows.NewTable(name, columns, indexes)` | `kv.rows.wp_NewTable`, after `wp_slice_literal` for the two slices. It gives `isTable` |
| `rows.Text(s)`, `rows.Number(n)`, `rows.Bool(b)` | `kv.rows.wp_Text`, `wp_Number`, `wp_Bool` |
| `rows.Get`, `rows.GetForUpdate` | `kv.rows.wp_Get_stored`, `wp_GetForUpdate_stored`: the slice has `table.rowOf key` of what the transaction has noted |
| `rows.Put`, `rows.Delete` | `kv.rows.wp_Put_stored`, `wp_Delete_stored`: the transaction after them, with `table.Puts` or `table.Deletes` |
| `rows.Insert`, `rows.Remove` | `kv.rows.wp_Insert`, `wp_Remove`, with `table.Inserts` or `table.Removes` |
| `rows.List`, `rows.ListBy` | `kv.rows.wp_List_stored`, `wp_ListBy_stored`: a page of `kv`, as `StoredApp.wp_List` gives it |
| `rows.GetIn`, `rows.ListIn`, `rows.ListByIn` | `kv.rows.wp_GetIn`, `wp_ListIn`, `wp_ListByIn` |
| `rows.Read(table, page[i])` | `kv.rows.wp_Read` |
| `row[i].Text`, `row[i].Number` | `kv.rows.wp_row_text` and `kv.rows.wp_row_number` in `Wandler/Proof/RowsKit.lean`: they give `Rows.textAt row i` and `Rows.numberAt row i` |

The rules with `_stored` in their names are for a `StoredApp`, and ask for `S.inDatabase names`
(`Wandler/Proof/RowsKit.lean`). An application of another kind has the same rules without `_stored`, for a model `A`
with `A.inDatabase names Stores ∗ A.isApp names` (`Wandler/Proof/Rows.lean`). As for package `kv`,
what a transaction has read is known to be a row of the state only when it commits. `table.rowOf` reads a row off any
bytes, so the code before the commit needs no such knowledge. A function that makes a new row of what was read, such
as `calendarRow(room, bookingIn(old))`, gets a rule for every value: a row that fits, and the row of the model if the
values are those of a booking (`wp_calendarRow_of_any`).

Put what each way through a transaction reads and writes into theorems of plain Lean, as the section *The transactions*
of `BookTableStores.lean` does: `commits_booked` says that the transaction of a new booking is the action of the model
and that `Stores` holds after it. The proof of the Go function then ends with it.

Small things that cost time:

* Give the list to `wp_slice_literal`, as in `wp_apply wp_slice_literal ((bookingRow wanted false).map goValue)`.
* Fold the name of the table before `wp_NewTable`: `rw [show go!"bookings" = bookingsTable.name from rfl]`.
* `wp_ListBy` leaves `(Rows.Value.text room).plain` where you expect `room`. They are the same by definition, and a
  later `iframe` does not see it: give the lemma about the page its arguments by name.
* Two tables need one step for the other table after each write: `Rows.Table.Holds.congr` with the field `others`, and
  that a table of the database is of one of them only (`apart`, from `Rows.Table.Has.same`).

### What you do not get

A key of several columns, a key that is a number, a range of values of an index, and an index of two columns are not
there. `ListBy` is for one value, in the order of the keys. A table that another program writes to cannot be used.

## Answer with pages

An application for a browser answers with HTML. Three packages help, and all are verified:

| Package | For |
|---|---|
| `html` | pages. What a user has sent goes into them as text, and stays text |
| `browser` | the answer to a form (`SeeOther`), cookies, and `Guard` against forms that a page of another site sends |
| `static` | a style sheet, or another file that is a part of the program |

`examples/board` uses all three. Its pages are in `pages.go`, and those of its model in `Wandler/Examples/BoardPages.lean`.

### In Go

A function for each page returns an `html.Document`, and `html.Respond` sends it. Write one for each part that you need more than once:

```go
func notesPage(user string, notes []string) html.Document {
	return html.Document{
		Language: "en",
		Title:    "Notes",
		Head:     html.Void("link", html.Attr("rel", "stylesheet"), html.Attr("href", "/style.css")),
		Body: html.Group(
			html.Element("h1", nil, html.Text("Notes of "+user)),
			html.Each(uint64(len(notes)), func(i uint64) html.Content {
				return html.Element("p", nil, html.Text(notes[i]))
			}),
		),
	}
}
```

There is no function that takes text for HTML, so there is nothing to escape and nothing to forget. An unknown element or attribute
makes the program panic, and the proof of your function has to show that it uses none. `Html.normalElements`, `Html.voidElements`,
`Html.plainAttributes` and `Html.urlAttributes` in `Wandler/Html/Whatwg.lean` list those that are known.

Each route that changes something is behind `browser.Guard`, and sends the browser to another page when it is done. So loading that
page again does not send the form again:

```go
	m.Handle("POST", "/notes", browser.Guard(s.serveAdd))
```

```go
func (s *server) serveAdd(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	params, isForm := r.Form()
	...
	browser.SeeOther(w, "/")
}
```

A `GET` must not change anything. `Guard` lets a request pass that has neither the field `Sec-Fetch-Site` nor `Origin`, and a browser
sends such a `GET` to a server without TLS, also if a page of another site has a link to it.

With package `account`, a form sends the name and the password to a handler of yours. It calls `accounts.Login`, `accounts.SetCookie`
and `browser.SeeOther`, and answers itself with a page if the password is wrong. `Register`, `Logout`, `LogoutAll`, `ChangePassword` and
`IsAccount` are for the other forms. `ChangePassword` does not look at how long the new password is.

`static.New` takes the content of a file as a string. The translation to Lean does not know `go:embed`. So in a program that is
proved, a function returns the content, and the `.toml` file of the package names it as trusted (`docs/trusted.md` says what this
means).

### In the model

The model has its pages too, with the functions of the same names in `Wandler/Html/Encode.lean`:

```lean
def notesPage (user : Bytes) (notes : List Bytes) : Html.Document where
  language := ascii "en"
  title := ascii "Notes"
  head := void (ascii "link") [attr (ascii "rel") (ascii "stylesheet"), attr (ascii "href") (ascii "/style.css")]
  body := element (ascii "h1") [] (text (ascii "Notes of " ++ user)) ++
    notes.flatMap fun note => element (ascii "p") [] (text note)
```

The response to a result of an action is `.html 200 (notesPage user notes)`, or `.seeOther (ascii "/")`. A route behind `Guard` has
`guarded` in front of what it does, and one of `static` has `.respond (file.response request)`.

These theorems say what a browser makes of it:

| Theorem | It says |
|---|---|
| `Response.html_reads` | the body of the response is a document by the grammar of the HTML Standard, and its elements are those of the page |
| `Html.IsDocument.unique` | no other document has these bytes. So each text that a user has written is there as this text |
| `Request.isFromOtherSite_of_page` | if a page of another site has made a browser send a `POST`, and the browser adds the fields of the Fetch Standard (`Request.IsFromPage`), `guarded` refuses it |
| `StaticFile.not_modified_digest` | a client that gets a 304 has named the tag of the file that it would have got |
| `App.ProducesOnWire.without` (`Wandler/App/Without.lean`) | if a request takes no action, clients can see the same without it. So a form that `guarded` refuses has changed nothing |

`Wandler/Examples/BoardHistory.lean` uses them for theorems about what people see. `Shows` has the articles that a browser shows of an
answer, and `listPage_injective` says that a page shows only one list. Theorems about lists can then speak of articles, and
not of bytes.

### In the proofs

| Go | Lean |
|---|---|
| a function that returns an `html.Content` or an `html.Document` | `wp_html` and `html_done` in `Wandler/Proof/HtmlSteps.lean` |
| `html.Each(n, f)` | `html.wp_Each`, with the contents that `f` returns |
| `html.Respond(w, status, page)` | `html.wp_Respond` |
| `browser.Guard(f)` | `browser.wp_Guard`: if `f` does `procedure`, this does `guarded procedure` |
| `browser.SeeOther(w, path)` | `browser.wp_SeeOther` |
| `accounts.Login(name, password)` | `account.wp_Login`, and `wp_Register`, `wp_Logout`, `wp_LogoutAll`, `wp_ChangePassword`, `wp_SetCookie`, `wp_IsAccount` |
| `file.ServeRoute` | `static.ServeRoute_does` |

A function that makes a part of a page has a proof of four lines. `wp_html` runs the calls of package `html`. Name the
theorems about the other functions that yours calls, and for `html_done` the definition in your model
(`Wandler/Examples/BoardPagesProof.lean` has the pages of the board):

```lean
theorem wp_note (note : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! note)) (Val #note))
    {{ RET #(goContent (Notes.note note)); True }} := by
  wp_start
  wp_auto
  wp_html [wp_link]
  html_done [Notes.note]
```

For these functions the application needs `StoredApp.KeepsAccounts`, which is `StoredApp.HasAccounts` without what it says of the
responses: they are yours.

That a response is allowed follows from `Response.html_valid`. The tactic `html_valid [definition, …]` shows its two hypotheses.

### What you do not get

* No theorem is about a browser. `IsDocument` says what the HTML Standard makes of bytes that are written as in its section on
  writing documents. A browser also repairs pages that are not, and moves elements that are in a wrong place, such as a `div` in a
  `p`. Nothing checks that, and it cannot make an element out of a text.
* `Guard` believes `Sec-Fetch-Site`. A browser without it, or a server without TLS, leaves `Origin`. `Guard` compares its host with the
  field `Host`, and not the scheme, so a proxy has to send `Host` on as it came. A page with `Referrer-Policy: no-referrer` sends
  `Origin: null` then, and `Guard` refuses its forms.
* `html.Respond` also sends a `Content-Security-Policy`, which forbids scripts and the content of other sites. That is a second line
  of defence, and no theorem says what it does.

## Errors and what they mean

| Message | Often the reason |
|---|---|
| `wp_auto: no progress` right after `wp_apply` | `wp_apply` has already run on. Remove the `wp_auto` |
| `wp_auto: no progress` before `return c`, where `c` is a Go constant | import `Wandler/Proof/AppSteps.lean`, and `wp_auto` unfolds `c` |
| `wp_auto` stops at `if: #(decide …)` | `wp_if`, or `wp_if h`, or `wp_if_destruct` |
| `wp_if: give a proof of the condition …` | `word` and the hypotheses do not decide it. The message shows the condition |
| `the initialization of an imported package is not proved here` | import the module that proves the initialization of that package, such as `Wandler/Proof/Json/Init.lean` |
| `cannot apply … to any subexpression in evaluation position` | another call comes first, or the rule has another form than the code: see the table in step 2 |
| `cannot frame x ↦* List.map (f ∘ g) …` | the same list in another form. Give the form that is needed with `rw [show … = … by …]` |
| `isplit: … is not a separating conjunction` | `iframe` has already proved the other parts. Go on with the last one |
| `did not find an occurrence of the pattern (ascii "accounts", …)` | the goal has the bytes of the string. Write `show` with the string, or prove the equation in a `have` with `rfl` |
| `failed to unify` after you stored a struct or a string | fold it back: `rw [show … = … from rfl]` |
| `Invalid pattern: Not enough arguments` | a variable in a pattern has the name of a definition |
| `failed to synthesize FuncUnfold f …` | the Go function has the name of something in Lean, and is `f'` in the translation, such as `list'` |
| `wp_call: could not find a function call expression at the head` | the function is a `func` in a call. First ``rw [← recv_eq_func_mk BAnon (BNamed "i")]``, with the name of its parameter |
| `failed to synthesize IsPkgInit … pkg_id.….input` | import the proofs of the package, here `Wandler.Proof.Input` |
| `The environment does not contain List.wp_…` | a variable has the name of the package, such as `secret`. Rename it |
| `unexpected token '#time'` | `#` and the name of a variable are a command of Lean. Rename the variable in the theorem |
| `decide` or `rfl` fails for `Bytes.ofNat 100` | `simp only [ofNat_literal]` (`Wandler/Proof/Digits.lean`), then `decide` |
| a goal about `w64`, `sint.Z` or `uint.nat` | `word`, with all limits as hypotheses |

## How much work it is

Counted in lines. The ledger was first written before the library had anything for an application with a database (column 1).
Then came `StoredApp`, `RouteTable`, `GotPages` and the commands for the packages (column 2), and then package `input`,
`json.ArrayOf`, `json.RespondError`, `Wandler/Kv/Tables.lean` and `kv/serve` (column 3). The bookings were written with this document, by
somebody who had not seen Wandler before, in the order of the steps, when the library was as in column 2 (column 4). Column 5 has
them with the library as it is now. The last column is what `scripts/new-app.sh` makes.

| Part | 1. Ledger | 2. Ledger | 3. Ledger | 4. Bookings | 5. Bookings | Starter |
|---|---|---|---|---|---|---|
| Go: handlers, tests, program | 422, 293, 138 | 413, 293, 138 | 356, 293, 35 | 392, 337, 136 | 334, 337, 33 | 113, 59, 29 |
| the model, without proofs | 271 | 271 | 243 | 280 | 249 | 114 |
| theorems for clients, with their explanations (`…Guarantees.lean`) | 168 | 165 | 167 | 167 | 163 | 56 |
| proofs about the model (`…Facts.lean`, `…History.lean`) | 937 | 882 | 876 | 995 | 970 | 168 |
| proofs about the database (`…Stores.lean`) | 486 | 419 | 346 | 373 | 305 | 66 |
| proofs about the handlers (`…RowsProof.lean`, `…Proof.lean`) | 1864 | 1550 | 1208 | 1436 | 1092 | 380 |
| `main` and the executions (`…Server.lean`) | 333 | 150 | 97 | 150 | 92 | 66 |
| all of Lean | 4059 | 3437 | 2937 | 3401 | 2871 | 850 |

The bookings needed 364 more lines that were not there, and that are now in the library: `Wandler/App/Before.lean`,
`Wandler/Json/Strings.lean` and `Wandler/Kv/SortedPages.lean`.

What is still the same in all of them, with other names, is `isServer`, `wp_New`, and the proofs for the JSON of one object, which
have about 20 lines each. The script writes the first copy of these.

The relay was made with `scripts/new-app.sh relay` and then changed to use `ServiceApp`, when `Wandler/App/Service.lean`,
`ServiceNodes.lean` and `JobsSound.lean` were new (839 lines, now in the library). It has two tables, a job that asks another
server, a thread that starts this job for the items that are left, and a setting:

| Part | Relay | Starter |
|---|---|---|
| Go: handlers, tests, program | 197, 123, 42 | 113, 59, 29 |
| the model, without proofs | 160 | 114 |
| theorems for clients and about the other server, with their explanations (`…Guarantees.lean`) | 109 | 56 |
| proofs about the model (`…Facts.lean`, `…History.lean`) | 483 | 168 |
| proofs about the database (`…Stores.lean`) | 119 | 66 |
| proofs about the handlers and the jobs (`…Proof.lean`) | 718 | 380 |
| `main` and the executions (`…Server.lean`) | 93 | 66 |
| all of Lean, without `…Example.lean` | 1682 | 850 |

Of the 1497 lines of Lean that are not empty, about 410 are the same as in the starter after the names are changed. What the job, the
question to the other server and the setting took:

| For | Lines |
|---|---|
| the job in the model (`deliver`) | 8 |
| the job in Go, with its two transactions and the question (`wp_deliver`, `wp_question`) | 126, of which one `wp_apply` for `wandler.Ask` |
| the start of the job in the handler (`wp_fork`, `works_any`) | 9 |
| the thread that goes through the items when a process starts (`wp_resume`, and its start in `wp_New`) | 96 |
| the setting: `targetOf`, `configured`, and the lines of `wp_main` that read it | 13 |
| every execution: `runs`, and one line in each theorem | 7, and 1 each |
| what holds at every moment of a model with a job (`Good`, `Ok`, `Later`, and their proofs up to `App.Run.good`) | 230 |

The largest part that is new is the last one. For a model without jobs it is short, because a request that acts once knows
nothing that another request can make false. Before `ServiceApp`, the shop needed `Wandler/Examples/ShopNodes.lean` (267 lines) for
`runs` and the executions, and `cmd/herald`, whose job sends one line and uses no database, needed 347 lines for its job, `main` and
the executions.

These are the numbers of the relay as it was first written, when only a process that started tried the items again. That it does so
while it runs, with a limit and longer waits, took 91 more lines of Go without the tests, and 288 of Lean: 190 in `RelayProof.lean`
(the limit 91, and the two loops `wp_deliverNext` and `wp_redeliver` instead of `wp_resume`), 41 in `RelayStores.lean` for the table
`waiting`, 56 in `RelayServer.lean` for two settings that are numbers, and 1 in the model, in a comment. `RelayFacts.lean` and the
four theorems did not change.

### With package `kv/rows`

`examples/booktable` is the bookings once more, for the same model and with the same theorems for clients, with its data
in two tables of package `kv/rows`. The model, its proofs and the words of the theorems are those of the bookings, and
are not counted twice. Column 2 is the example as it was first written. Then the parts of its proofs that are not about
bookings went to the library (`Wandler/Kv/RowsKit.lean`, `Wandler/Proof/RowsKit.lean`), and column 3 is the example
as it is now.

| Part | 1. Bookings, `kv` | 2. Bookings, `kv/rows`, at first | 3. Bookings, `kv/rows` |
|---|---|---|---|
| Go: handlers, tests, program | 334, 337, 33 | 405, 371, 39 | 405, 371, 39 |
| theorems for clients (`…Guarantees.lean`) | 163 | 166 | 166 |
| proofs about the database (`…Stores.lean`) | 305 | 637 | 559 |
| proofs about the handlers (`…RowsProof.lean`, `…Proof.lean`) | 1092 | 1243 | 1181 |
| `main` and the executions (`…Server.lean`) | 92 | 92 | 92 |
| these files of Lean | 1652 | 2138 | 1998 |
| reads of the database for a new booking, a repeated one, a cancellation | 3, 4, 4 | 3, 2, 2 | 3, 2, 2 |

So the version with `kv/rows` is not shorter: it has 346 lines more than the first. What is different:

* The formats are gone: `Booking.row`, its three lemmas about cutting a row, that a row is of one booking, and the
  proofs of the Go functions that write and read a row. `BookTableStores.lean` says which values the columns have, in 35
  lines, and the Go functions that read a row are proved to compute plain equations.
* 140 lines went to the library, where the next application finds them: the rules for `row[i].Text` and
  `row[i].Number`, that a row with one value changed still fits, keys of two parts, a page of an index as a page of the
  model, and the rules of package `kv/rows` in the words of `StoredApp`. That is less than the 250 lines that were
  expected: what is left of them is about the tables of this application, such as which rows of a state have a value.
* 175 lines are the theorems `commits_…`, one for each way through a transaction. The first version has this reasoning
  inside the proofs of the handlers, which are 62 lines shorter for it in this one.
* The Go functions make and read rows of six and eight values, where the first version joins strings. Their proofs are
  longer: `BookTableRowsProof.lean` has 484 lines, and `BookingRowsProof.lean` 333.
* One table for all rooms needs keys `ROOM/ID` and `ROOM/END`, where the first version has a table for each room. That
  is what a key of one column costs.
* That the rows of a state after a write are the rows that `Put` leaves is shown by hand for each table
  (`Rows.Table.Holds.of_mem`), in about 15 lines each.

The version with `kv/rows` asks the database less often, because a row has all columns of a booking, and `Insert` and
`Remove` do not read.
