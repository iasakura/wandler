# What the theorems trust

The theorems of Wandler are about a model of the program. This document lists what has to be true so that they
hold of the program that runs: each part that no proof covers, what is believed of it, and which test looks for
errors in it. A test can find an error, not show that there is none. *Limits* in the [README](../README.md) gives
the reasons at more length, and says what the theorems do not speak of. How to run a service so that the rows about
the database and the machines hold is in [operations.md](operations.md).

* [Below the program](#below-the-program)
* [The network](#the-network)
* [The database](#the-database)
* [Settings, secrets and clocks](#settings-secrets-and-clocks)
* [Functions that the models say nothing of](#functions-that-the-models-say-nothing-of)
* [The functions of each main.go](#the-functions-of-each-maingo)
* [What a reader may expect, and no theorem says](#what-a-reader-may-expect-and-no-theorem-says)
* [What to read for one theorem](#what-to-read-for-one-theorem)

To see which functions of a package are trusted, read `trusted` in its file `Wandler/Code/…/NAME.toml`. Their models
are in `Wandler/TrustedCode/…/NAME.lean`. The other functions of Wandler that the programs call are translated by goose.
Those of Go's standard library are translated too, or have a model in Perennial.

## Below the program

| Part | What is believed | What looks for errors |
|---|---|---|
| Lean, and its axioms `propext`, `Classical.choice` and `Quot.sound` | Lean accepts only proofs | `Tools/Audit.lean` fails if a theorem uses another axiom or `sorry` |
| goose, and Perennial's model of Go | They describe what the program does | The tests of Perennial. CI translates the code again and compares |
| The hypotheses `go.Semantics` and `Assumptions` | See below | `Tools/Overlap.lean`, for the simplest contradictions |
| The Go toolchain and runtime | The compiled program does what Go's specification says, on linux/amd64 with the compiler gc, where an `int` has 64 bits | The tests of Go |
| The operating system | A process that ends, or is killed, has done the start of what it would have done | `cmd/stop_test.go`, `TestPostgresHistoriesOfKilled` |

Each public theorem has hypotheses in square brackets, such as `[go.Semantics]` and `[cmd.ledger.Assumptions]`. They
are how Perennial gives Go its meaning: a list of equations on the constructs and functions of Go. If two of them
contradicted each other, every theorem would hold and say nothing. Neither Perennial nor Wandler has a proof that
they do not. `Tools/Audit.lean` cannot see this, because hypotheses are not axioms.

`Tools/Overlap.lean` looks for the simplest contradiction: two rules with the same left side and different right sides,
such as two codes for one function. It compares the rules that goose generates with each other and with those of
`go.Semantics`. It does not compare the rules inside `go.Semantics`, which are Perennial's, nor those of how types are
represented, and it is no proof.

Perennial lists the places where its model is known to differ from Go in
[`docs/KNOWN_LIMITATIONS.md`](https://github.com/mit-pdos/perennial/blob/1d74e75cefdbad2a78b27ebdb681194560922b06/docs/KNOWN_LIMITATIONS.md).
Some are marked as unsound: a proof can then hold of a program that does something else. Code for Wandler must stay away
from them. Those that Go code meets most easily:

* The model evaluates an expression in one order, and Go leaves some of it open. Do not call a function that changes a
  variable in an expression that also reads the variable.
* Do not add entries to a map in a loop over that map.
* Do not call a function value that may be nil.
* Do not take the address of a field through a pointer that may be nil.
* Do not make a slice whose length a client can choose freely: the model has no limit for it.

## The network

| Part | What is believed | What looks for errors |
|---|---|---|
| `tcp/tcp.go` | It does nothing that `Wandler/Net/Impl.lean` does not allow. What `Read` and `ReadFull` return is the next part of what the client sent. If `Write` or `WriteParts` returns false, the client gets only a start of the data. After `Close` has returned, nothing is read or sent. Each connection has a number of its own. `Wait` does nothing in the model: what it has read counts as received when `Read` returns it | `tcp/model_test.go`, and the other tests in `tcp` and `tcp/internal`, with the race detector |
| `tcp/tls.go` and Go's `crypto/tls` | As `tcp/tcp.go`, for the data inside TLS. In no model: that nobody else can read the data, and that the other side is the one that its certificate names | `tcp/tls_test.go` |
| `tcp/dial.go` | It does nothing that `Wandler/Dial/Impl.lean` does not allow. `DialKept` gives out only connections to the same address, inside TLS or not as asked, with nothing on them that was not read. The model does not say that a connection is used again | `tcp/dial_test.go`, `tcp/kept_test.go` |
| `LimitDialed`, `EndedDialed`, `LostDialed` | Nothing: the first does nothing in the model, and the others return any Boolean | The same |

## The database

| Part | What is believed | What looks for errors |
|---|---|---|
| `kv/kv.go`, `kv/store/client.go`, `kv/store/holding.go` | With the database behind them, they do nothing that `Wandler/Kv/Impl.lean` does not allow: transactions are strict serializable, `Failed` means that nothing was written and nothing will be, and what is committed stays | `kv/store/client_test.go`, and `TestMemoryHistories` and `TestPostgresHistories`, where the model has to explain every answer. `Replay.isExplanation_explained` proves that the program that decides this accepts only histories of the model |
| `store.Postgres` and PostgreSQL | Advisory locks; that a statement at `READ COMMITTED` sees what was committed before it started; that a commit is visible before its locks are free; that an error `25P02` means that the `COMMIT` was not carried out; and the argument in `kv/store/postgres.go` that the model follows from these | `TestPostgresHistories`, `TestPostgresHistoriesOfKilled`, `TestPostgresConnectionsCut`, `kv/store/timeout_postgres_test.go`. `TestPostgresHistoriesFindErrors` checks that they find errors |
| `store.SQL` and its database | The level `SERIALIZABLE` of the database is strict serializable. `kv/store/sql.go` says for which databases and settings this is so | `kv/store/sql_test.go`, `TestPostgresHistories` |
| Views (`kv/store/view.go`, `view_sql.go`) | A view reads one state of the database, not older than its start | `kv/store/view_test.go`, `view_postgres_test.go`, `TestPostgresHistories` |
| `kv/store/together.go` | One statement has one snapshot, and each request gets its own part of the answer | `TestPostgresTogether` |
| `declare` in `kv/rows/declare.go`, and `kv/store/columns.go` | A table that package `kv/rows` has declared is to package `kv` as any other: a value that was put is the value that is read, and keys are in the order of their bytes. `store.Postgres` keeps such a table in SQL tables with columns. It carries out a put only if the value is a row as SQL will write it again, and otherwise the transaction does not commit. The argument is in `kv/store/columns.go`. That the indexes of a table agree with it is proved, and not trusted | `kv/store/columns_test.go`, `kv/store/columns_postgres_test.go`, and `TestPostgresHistories`, which uses such tables too |
| `store.Memory` | As `kv/kv.go`, for one process that does not start again. See below | `TestMemoryHistories` |
| The driver [pgx](https://github.com/jackc/pgx) | As the database | The tests on PostgreSQL |
| How the service is run | No other program writes to the table, the database keeps what it has committed, also after a failover, and all servers of a table use the same kind of store. For a table with columns: no other program writes to its SQL tables or changes their columns while a server runs, and all servers declare it with the same columns | `kv/store/kinds.go` refuses a mix of kinds. A server does not use a table whose columns in the database are not those that it declares. `store.OpenSerializable` does not open a database that has rows in such tables, as `store.SQL` does not read them. The rest is in [operations.md](operations.md) |
| `snapkv/` and the database behind it | They do nothing that `Wandler/SnapKv/Impl.lean` does not allow. There is only a database in memory, and the model is for one process | `snapkv/store/*_test.go` |

Without `-driver`, the programs keep their data in `store.Memory`. Then each process has a database of its own, which is
gone when the process ends. So what the theorems say of several nodes, and of a program that starts again after a crash,
does not hold of programs that run in this way: the models have one database, and it stays.

## Settings, secrets and clocks

| Part | What is believed | What looks for errors |
|---|---|---|
| `settings/` | `Get` returns the same string for a name each time, until the process ends | `settings/*_test.go` |
| `secret/` | `Fits` and `Digest` return the same for the same arguments each time. A password fits what `Hash` returns for it. `NewToken` returns 26 letters and digits. In no theorem: that only the right password fits, that two tokens have two digests, and that nobody guesses a token | `secret/*_test.go` |
| `clock/` and Perennial's models of Go's package `time` | The monotonic clock does not go back while the process runs. The date is any number. `Sleep` returns at any time. `no_order_after_lifetime` says itself what it assumes of the clocks | `clock/*_test.go`, `cmd/shop/lifetime_test.go` |

## Functions that the models say nothing of

| Function | In the model |
|---|---|
| `Count`, `Event`, `Print` and `Serve` in `observe/` | They only return. In fact they write to standard error, count, and answer on another port. The connections of that port are in no history |
| `ticks` in `log.go`, `unixTime` in `date.go` | Any number. So no theorem says that the times in the log or the header field `Date` are right |
| `pause` in `pause.go` | It returns at any time |
| `isLimited` and `withFailure` in `account/account.go`, which count wrong passwords | Nothing is trusted: the proofs show that they return. The model lets the server answer `limited` at any time, and never says that it has to. `TestLimit` and `TestLimitAtOnce` in `account/account_test.go` look at when it does |
| `logPanic` in `wandler.go` | It has none, and nothing is trusted: the proofs show that it is not called |

What is believed of the first three is that they return or wait, and change nothing that the program or its clients see.

## The functions of each main.go

`cmd/ledger`, `cmd/board`, `cmd/booking`, `cmd/booktable`, `cmd/docsdb`, `cmd/relay` and `cmd/starter` have theirs in `kv/serve/serve.go`, and `cmd/board` has one more.

| Function | In the model | Programs |
|---|---|---|
| `random` | Any number. That it is hard to guess is in no theorem | `docs`, `docstls`, `docssnap`, `shop`, `shopv1`, `tickets` |
| `fail`, and `Fail` in `kv/serve/serve.go` | It returns. In fact the process ends | All |
| `halt` | It never returns and does nothing. In fact the process ends | `docssnap`, `shop`, `shopv1`, `ledger`, `board`, `booking`, `booktable`, `docsdb`, `relay`, `starter`, `counts` |
| `waitForSignal`, `waitForBalancers`, `waitAnHour`, `waitAWhile`, `pause` | They return at any time | Those that stop when asked to, and those with jobs |
| `connect` | Nothing. In fact it chooses the database, before the first transaction | `docssnap`, `shop`, `shopv1` |
| `configure` | It returns any string. In fact it reads the flags, chooses the database, and returns the address | `ledger`, `board`, `booking`, `booktable`, `docsdb`, `relay`, `starter`, `counts` |
| `styleSheet` | It returns some string, the same each time. In fact it returns the file `style.css`, which `go:embed` has put into the program: goose does not know `go:embed` | `board` |

A process that ends has done the start of what the model goes on to do. The theorems hold at every moment of an
execution, so they hold of a process that ends in `fail`, `Fail` or `halt`.

## What a reader may expect, and no theorem says

* **That a request gets an answer.** All theorems say what answers can be, not that there is one. A model lets each
  transaction fail for no reason, and lets a server stop. So an error that makes a server slow, or ends it, is in no
  theorem. Tests look for these.
* **What a browser does.** `Wandler/Html/Whatwg.lean` says what the bytes of a page mean, `readSetCookie` what a field
  `Set-Cookie` says, and `Request.IsFromPage` what a browser sends for a page of another site (`Wandler/Http/Browser.lean`).
  They follow the HTML Standard, RFC 6265 and the Fetch Standard, which each definition cites, and no test runs a browser. A
  browser also repairs pages in which elements are in wrong places, and nothing checks that. No theorem says what the field
  `Content-Security-Policy` of `html.Respond` does.
* **That a response which was cut off means anything.** `seen history` has the responses that left whole.
* **Which error codes HTTP/2 uses.** `MaySendAll` allows nearly any in RST_STREAM and GOAWAY. `scripts/h2spec.sh` tests
  them. *Where the rules are lenient* in `Wandler/Http/H2/Connection.lean` has the other places where the rules allow more
  than the RFC.
* **That executions with answers exist.** Lean proves that the programs can start, with examples in
  `Wandler/Service/Machine.lean`, `Wandler/Kv/Nodes.lean` and `Wandler/Examples/ShopNodes.lean`, and that there are databases
  to start with (`opens_example`). For the starter, the ledger, the bookings, the board, the counts and the shop it proves, of a
  history with answers that a client of the program saw, that the model allows it and that the hypotheses of the theorems
  about clients hold of it (`Wandler/Examples/…Example.lean`). For the relay it proves less: that each word of its
  theorems holds of such messages, and not that the model allows them together (`Wandler/Examples/RelayExample.lean`).
  That an execution of the program has such a history, which
  is the first hypothesis of these theorems, is shown by the tests only, which run the programs.

## What to read for one theorem

Lean checks that a theorem follows from its hypotheses. A person has to check that the theorem says what the
application should do. For that, one has to read its statement, and each definition that the statement uses. This
command lists them, with their files and lines:

```
lake env lean --run Tools/Reading.lean Wandler.Rooms.no_double_booking
```

It takes several theorems too. For the theorems about clients in the files `Wandler/Examples/…Guarantees.lean` of one
application, the list has about 1,900 to 2,500 lines, and 4,100 for the shop. It has 4,100 for `cmd/counts` too, as its
clients may speak HTTP/2: 2,000 of these lines are about that. All of Wandler is about 150,000 lines
without the translated Go code. Most of the list is the same for every application: the grammar of HTTP messages (`Wandler/Http`), JSON
(`Wandler/Json`), and the models of the network and of the database (`Wandler/Net`, `Wandler/Kv`,
`Wandler/TrustedCode`). Only 100 to 500 lines, and 1,200 for the shop, are about the application itself
(`Wandler/Examples`, `Wandler/App`).

The list does not have the definitions of Perennial, Iris and Lean, notations, and the lines of the translated Go code,
which it only counts. CI translates the Go code again and compares, so one can read the Go code instead.
