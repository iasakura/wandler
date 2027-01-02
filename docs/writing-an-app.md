# Writing and proving a new application

This document says how to make a new application with Wandler and prove theorems about what its clients see. It is
for Go developers. You need to read simple Lean 4 (structures, inductive types, theorems with hypotheses). You do
not need to know Iris, the logic of the proofs about Go code: step 7 says which rule to use for which line of Go.

The example is the ledger: `examples/ledger` moves money between accounts, `cmd/ledger` serves it, and several of
these processes may use one PostgreSQL. Read the files named here beside this text. If your application

* keeps its state in memory and runs as one process, read `examples/stock` and `Wandler/Examples/Stock*.lean` too;
* has logins, read `examples/shop` and `Wandler/Examples/Shop*.lean`;
* asks other servers, or needs settings or the computer's date in its model, also read the shop: its machine is the
  one of `Wandler/Service/`, and steps 8 and 9 are different.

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
* [Errors and what they mean](#errors-and-what-they-mean)
* [How much work it is](#how-much-work-it-is)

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
| `cmd/ledger/main.go`, `pgx.go` | the program | 2 |
| `scripts/translate.sh` | the list of packages to translate: add both | 3 |
| `Wandler/Code/…/cmd/ledger.toml` | which functions of `main.go` are trusted | 3 |
| `Wandler/TrustedCode/…/cmd/ledger.lean` | what these functions do in the model of Go | 3 |
| `Wandler/ManualProof/…/cmd/ledger.lean` | a file that only has an import | 3 |
| `Wandler/Code/…/ledger.lean`, `Wandler/GeneratedProof/…/ledger.lean` | made by the script: do not edit | 3 |
| `Wandler/Examples/Ledger.lean` | the model, without proofs | 4 |
| `Wandler/Examples/LedgerFacts.lean` | facts about states of the model | 5 |
| `Wandler/Examples/LedgerHistory.lean` | words for what clients see, and the theorems for the model | 5 |
| `Wandler/Examples/LedgerStores.lean` | how a database holds a state | 6 |
| `Wandler/Examples/LedgerRowsProof.lean` | the Go functions that use no database | 7 |
| `Wandler/Examples/LedgerProof.lean` | the handlers and the server | 7 |
| `Wandler/Examples/LedgerServer.lean` | `main` and the initialization of the packages | 8 |
| `Wandler/Examples/LedgerNodes.lean` | the executions | 9 |
| `Wandler/Examples/LedgerGuarantees.lean` | the theorems of step 5, for every execution of the program | 9 |
| `Wandler.lean` | imports: add the last file, so that `lake build` and the audit see all of them | 9 |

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
* **It changes something.** `retry.Do(tries, func(t uint64) bool { … })` with `kv.Get`, `kv.GetForUpdate`, `kv.List` and
  `kv.Put` in the function. The function may run several times, so it must set its results anew each time. If the outcome is
  `kv.Unknown`, nobody knows whether the transaction was committed: call `stop`, which ends the process.

Make a request that changes something repeatable. The client of the ledger chooses the ID of a transfer, so it may send a
`PUT` again after a crash.

These habits make the proof short. The first two are needed: no rule in the library fits the other form.

| Write | Not | Why |
|---|---|---|
| `row := rows[i]`, then `row.Value` | `rows[i].Value` | the rule `wp_load_slice_index` reads a whole element |
| use a value only if `ok` is true | `body, _ := json.Body(r)` | the rules say nothing about the value if `ok` is false |
| `for i := uint64(0); i < uint64(len(s)); i++` | `for _, x := range s` | the examples to copy from have this loop |
| one function for each loop and for each text format | a long handler | each function gets one theorem |
| a writer and a reader for each row format, side by side | formats in the handlers | they get one lemma: what is written is read |
| numbers in keys with a fixed count of digits | `"1"`, `"10"`, `"2"` | `kv.List` is in the order of the bytes |
| `source`, `target` | `from` | `from` is a word of Lean, and the translation keeps the names |

Say in a comment why an addition cannot overflow. The proof will need the reason, and the reason may be an assumption
about the first database, as here: the sum of all balances fits into 64 bits.

Test the package with the database in memory (`store.NewMemory`) and `-race`, also with several goroutines. It is much
cheaper to find a mistake now than in step 7.

`main` stays small. What uses the standard library goes into functions of their own, which are trusted: signals, flags,
the choice of the database, and the end of the process. Copy them from `cmd/ledger/main.go`.

## Step 3: translate it

1. Add `./examples/NAME` and `./cmd/NAME` to both lists in `scripts/translate.sh`.
2. Write `Wandler/Code/github_com/iasakura/wandler/cmd/NAME.toml`. It says that only `main` is translated, and names the
   trusted functions.
3. Write `Wandler/TrustedCode/github_com/iasakura/wandler/cmd/NAME.lean`, with a model of each of them, such as
   `def waitForSignal.impl : val := λ: <>, #()`. It must allow all that the Go function may do. `configure` returns any
   string, and `halt` runs forever.
4. Write `Wandler/ManualProof/github_com/iasakura/wandler/cmd/NAME.lean` with the one import.
5. Run `scripts/translate.sh`, and build the result:

```sh
scripts/translate.sh
lake build Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.ledger
```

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
| a part of the state | it is still there later | `App.Run.prefix_follows` |

A theorem about several pages is a proof by induction over the pages (`GotAll`). The same theorem for one page is a fact about
states.

Try the theorems early. If one is false, the model or the sentence is wrong, and you have not spent time on Go proofs yet.

## Step 6: say what the database holds

`LedgerStores.lean` has two structures:

* `Stores accounts store done`: the database `store` holds the state `done`. It has one field for each table, with an equation or
  an "if and only if" for every key, and also the limits that the code needs, such as `fits : allMoney accounts < 2 ^ 63`.
* `Opens accounts store`: what you ask of the database before the first start. It implies `Stores` for the first state
  (`Opens.stores`). Give an example of such a database (`opens_example`). If there were none, the theorems would say nothing.

Then prove, still without Go:

* what a row that is there says, and what follows if there is none (`Stores.account_some`, `Stores.account_none`);
* what a page of a table is (`Stores.page`, from `Wandler/Kv/Pages.lean`). If the keys are numbers, use `Bytes.ofNat_lt_ofNat` in
  `Wandler/Kv/NumberKeys.lean`;
* that the writes of each transaction lead to the next state (`Stores.transfer_done`);
* for views, that the result is a function of the database (`look`, `Stores.look_unique`, `lookIn`): two states that one database
  holds give the same answer. For this, the rows must be readable in one way only (`Transfer.Valid.row_injective`).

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
| `if`, `switch` | `wp_if_destruct`, or `cases` on a `Bool` and then `wp_auto` |
| a `for` loop | say what holds before each turn (`ihave HI : …`), then `wp_for HI`; at the end of a turn `wp_for_post` |
| `rows[i]` | `wp_load_slice_index` |
| `append(s, x)`, `[]T{x, y}` | `wp_slice_append`, `wp_slice_literal` |
| `json.Int`, `json.String`, `json.Array`, `json.Object` | `json.wp_Int` and so on, with `json.areMembers_cons` for the members |
| `json.Body(r)`, `json.Respond(w, …)` | `json.wp_Body`, `json.wp_Respond` |
| `wandler.Lookup`, `r.Query()` | `wandler.wp_Lookup`, `wp_Request_Query` |
| `wandler.Cut`, `FormatUint`, `ParseUint` | `wp_Cut`, `wp_FormatUint`, `wp_ParseUint` |
| `kv.BeginView()` | `kv.wp_BeginView`: the action of the request is taken here |
| `v.Get`, `v.List`, `v.End` | `kv.wp_View_Get`, `kv.wp_View_List`, `kv.wp_View_End` |
| `retry.Do(tries, f)` | `kv.retry.wp_Do`: the action is taken when the transaction commits |
| `kv.Get`, `kv.GetForUpdate`, `kv.List`, `kv.Put` | `kv.wp_Get` and so on |
| an answer that needs no action, such as 503 | `App.refuse`, with the step `unavailable` |
| `m.Handle(…)` | `wandler.wp_Mux_Handle` |
| `health.Serving()` | `wandler.wp_Health_Serving` |

Three notions connect the code with the model:

* `(app accounts).remaining names requestId p` is what the request still has to do. It begins with the procedure of its route, and must
  end with `.respond response`, where `response` is what the handler wrote.
* `(app accounts).inDatabase names (Stores accounts)` says that the database always holds the state of the model. It can be used
  any number of times.
* `(app accounts).Commits (Stores accounts) txn action result` is what you prove of a transaction: wherever its reads are still right, the
  model can take `action` with `result`, and `Stores` holds after its writes. This is an ordinary proposition. Its proof uses
  step 6, `KvTxn.current_read` for what was read, and `KvTxn.apply_put` for what is written (`wp_move`).

The order that worked for the ledger:

1. the functions without the database (`LedgerRowsProof.lean`);
2. `isServer`, which says what the fields of the server are, and `serverRoutes`;
3. the reading handlers, each from `wp_BeginView_look`;
4. the function that builds the transaction (`wp_move`), and then the handler around `retry.Do` (`wp_transfer`);
5. for each route, `serveX_does`; then `serverRoutes_do`, `wp_ServeHTTP`, `wp_New` and `isServer_isHandler`.

Of the last group, only `serveX_does` and the list in `wp_New` depend on the application. Copy the rest.

Check one file at a time. This takes seconds, a build of everything takes much longer:

```sh
lake env lean Wandler/Examples/LedgerProof.lean
lake build Wandler.Examples.LedgerProof      # needed before another file can import it
```

## Step 8: prove main

Copy `LedgerServer.lean` and change the names. It has

* a theorem for each trusted function;
* `wp_main`, which follows `main` and uses `wp_Listen`, `wp_New`, `wp_fork` for `go`, and `wp_Serve`;
* the initialization of the packages: `examples_NAME_initialize'` has one line for each import of your package, the last import
  first, and the numbers `Hinit.2.2.1` count them;
* `table` and `table_ok`, which name every package that the program uses, also those that other packages import;
* `program` and `wp_program`.

## Step 9: connect to every execution

The machine, which is the definition of an execution, depends on what the program uses:

| The program uses | Execution | Theorem that connects | Example |
|---|---|---|---|
| no database | `Execution` | `App.adequacy`, or `App.adequacy_all` with `ServeAll` | `StockServer.lean` |
| a database, one process with crashes | `DbCrashExecution` | `App.adequacy_database_crash` | `DocsDbServer.lean` |
| a database, several processes with crashes | `DbNodesExecution` | `App.adequacy_database_nodes` | `LedgerNodes.lean` |
| also other servers, settings, secrets or dates | `ServiceExecution` | those of `Wandler/Service/` | `ShopNodes.lean` |

Copy `LedgerNodes.lean` and change the names. `nodes_adequate` takes `wp_program` and `Opens.stores`, and gives the history and that no
thread panics.

Then write `LedgerGuarantees.lean`: each theorem of step 5 again, for an `execution` and a database that `Opens`. Each proof is one
line. Explain each theorem in words, and say at the top of the file what the theorems assume and what they do not say. Add the file to
`Wandler.lean`.

## Step 10: check everything

```sh
lake build Wandler model                       # all proofs
lake env lean Tools/Audit.lean                 # no sorry, and no axioms but those of Lean
scripts/translate.sh && git status --short     # no difference after a commit
test -z "$(gofmt -l examples cmd)"
go vet ./examples/... ./cmd/...
WANDLER_MODEL=$PWD/.lake/build/bin/model go test -race ./examples/... ./cmd/...
```

Then start the program and send it requests with `curl`. The theorems do not say that it answers.

If it uses a database, run two processes on a real PostgreSQL too. The theorems trust the code in `kv/store`, and a test is the
only check of it. `cmd/ledger/postgres_test.go` kills the processes and cuts their connections to the database while clients send
requests, and checks the sentences of step 1 on the answers. `scripts/demo-ledger.sh` is a shorter version, for people to watch.

In `README.md`, add the theorem to *Status*, the folders to *Layout*, and the trusted functions of `main.go` to the paragraphs under *Limits* that begin with “Trusted”. If
the program has a build tag for a driver, add it to the line with `go vet -tags pgx` in `.github/workflows/ci.yml`. How to run
several processes is in [operations.md](operations.md).

## Errors and what they mean

| Message | Often the reason |
|---|---|
| `wp_auto: no progress` right after `wp_apply` | `wp_apply` has already run on. Remove the `wp_auto` |
| `wp_auto: no progress` before `return c`, where `c` is a Go constant | the constant is not unfolded: `unfold c`, then `wp_auto` |
| `unfold: failed to unfold c` | the constant was unfolded already. Remove the line |
| `wp_auto` stops at `if: #(decide …)` | say which it is: `rw [decide_true_of h]` or `rw [decide_false_of h]` |
| `cannot apply … to any subexpression in evaluation position` | another call comes first, or the rule has another form than the code: see the table in step 2 |
| `cannot frame x ↦* List.map (f ∘ g) …` | the same list in another form. Give the form that is needed with `rw [show … = … by …]` |
| `isplit: … is not a separating conjunction` | `iframe` has already proved the other parts. Go on with the last one |
| `did not find an occurrence of the pattern (ascii "accounts", …)` | the goal has the bytes of the string. Write `show` with the string, or prove the equation in a `have` with `rfl` |
| `failed to unify` after you stored a struct or a string | fold it back: `rw [show … = … from rfl]` |
| `Invalid pattern: Not enough arguments` | a variable in a pattern has the name of a definition |
| `decide` or `rfl` fails for `Bytes.ofNat 100` | use `ofNat_step` and `digit_eq` in `Wandler/Proof/Render.lean` |
| a goal about `w64`, `sint.Z` or `uint.nat` | `word`, with all limits as hypotheses |

## How much work it is

For the ledger, counted in lines:

| Part | Lines |
|---|---|
| Go: handlers, tests, program | 422, 293, 138 |
| the model, without proofs | 271 |
| theorems for clients, with their explanations (`LedgerGuarantees.lean`) | 168 |
| proofs about the model (`LedgerFacts.lean`, `LedgerHistory.lean`) | 937 |
| proofs about the database (`LedgerStores.lean`) | 486 |
| proofs about the handlers (`LedgerRowsProof.lean`, `LedgerProof.lean`) | 1863 |
| `main` and the executions (`LedgerServer.lean`, `LedgerNodes.lean`) | 333 |

`LedgerServer.lean`, `LedgerNodes.lean` and the end of `LedgerProof.lean`, from `serverRoutes_do` on (118 lines), are those of
`cmd/docsdb` with few changes: in the 117 lines for the initialization of the packages and `wp_program`, 19 lines of a diff remain after
the names are replaced.
