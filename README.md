# Wandler

A web framework for Go, to be formally verified.

Wandler copies the shape of `net/http` (`Handler`, `ResponseWriter`, `Serve`). Its Go code is
translated to Lean 4 by [goose][perennial] and reasoned about in the separation logic Iris, with
[Perennial][perennial]. The goal is a theorem about the framework that holds for every
application, and theorems about applications that never mention sockets, bytes or goroutines.

The name is the magic wand (`-∗`) and a handler. It is also German for *converter*, which is what
a middleware is.

```go
l, ok := tcp.Listen("localhost:8080")
if !ok {
	log.Fatal("cannot listen")
}
wandler.Serve(l, wandler.HandlerFunc(func(w *wandler.ResponseWriter, r *wandler.Request) {
	w.Write("Hello from " + r.Target + "\n")
}))
```

## The idea

The framework does not promise linearizability. It promises less, for every application:

* the handler is called at most once for each request;
* for the requests of one connection it is called in their order, and never before the response to
  the request before has left;
* the response leaves after the handler has returned, to the oldest unanswered request of its
  connection, and at most once;
* the server sends nothing else.

An application chooses what to say about the whole history of requests and responses
(`Contract.inv`), and the framework maintains it.

The usual choice is a model of the application (`App`): a state, the atomic actions on it with
their meaning and permissions, and for each request the actions it takes and the response it
computes from their results. `Contract.ofApp` turns a model into a contract, and `ofApp_good` says
that every history of the server is one that the model produces. A handler is proved to follow the
model with one rule, `App.commit`, which takes an action if the model permits it.

Authentication, authorization and revocation are then theorems about the model, in plain Lean,
which hold however the requests interleave (`Wandler/Examples/Docs.lean`). Where every request
takes exactly one action, each response is explained by one moment between the request's arrival
and the response, which is what linearizability asks; that this is the standard definition is not
proved. Applications whose requests take more actions are specified in the same way.

The history is not declared by ghost code. It is a function of the bytes received and sent
(`httpOf`), so the statement can be read, run and tested without Iris.

## Status

| | |
|---|---|
| Where a message ends does not depend on how TCP cuts the stream (`parse_append_done`, `parse_append_bad`) | proved |
| A response the framework writes, with the header fields the handler added, reads back as itself (`parseResponse_render`) | proved |
| Clients cannot make a history ill-formed (`wf_recv`) | proved |
| Specifications of the network operations against the model (`Wandler/Net/Specs.lean`) | proved |
| Accepting, receiving, taking a request to the handler, responding and closing keep the framework's invariant, and pass `queued`, `pre` and `post` between it and the connection (`Wandler/Framework/Steps.lean`) | proved |
| What the invariant gives at any moment (`httpInv_good`), and an example application (`pure_good`) | proved |
| Any application can give its handlers the fact that every earlier request of the connection has its response (`Contract.ordered`) | proved |
| The Go parser and printer compute the Lean ones (`Wandler/Proof/Parse.lean`, `Wandler/Proof/Render.lean`) | proved |
| **`Serve` meets its specification** (`Wandler/Spec/Serve.lean`): for every application, it keeps the framework's invariant and does not panic (`wp_Serve`) | proved |
| Specifications of `WriteHeader`, `AddHeader`, `ValidHeader`, `Write` and `HandlerFunc`, and of `Match` and `Cookie`, for the proofs of handlers (`Wandler/Proof/Writer.lean`, `Wandler/Proof/Request.lean`) | proved |
| Every history of a server with the contract of a model is one that the model produces (`ofApp_good`) | proved, from the framework's invariant |
| Specifications of the database operations against the model (`Wandler/Kv/Specs.lean`), and the rule by which a transaction is one action of a model whose state is in the database (`App.wp_commitTxn` in `Wandler/Kv/App.lean`) | proved |
| Authentication, authorization and revocation in the model of an example application (`Wandler/Examples/Docs.lean`) | proved |
| The handlers of the example (`examples/docs/`) follow its model, for any passwords, documents and source of tokens (`isServer_isHandler`, `wp_New` in `Wandler/Examples/DocsProof.lean`) | proved |
| The handlers of the same application with all its data in a database (`examples/docsdb/`) follow the same model, for any database and source of tokens (`isServer_isHandler`, `wp_New` in `Wandler/Examples/DocsDbProof.lean`) | proved |
| A program that is proved in Iris to serve a model behaves, in every execution, as the model (`App.adequacy` in `Wandler/App/Adequacy.lean`; `App.adequacy_database` in `Wandler/Kv/Adequacy.lean` and `App.adequacy_snapshot` in `Wandler/SnapKv/Adequacy.lean` for a program that also uses a database) | proved |
| A model with smaller actions has only histories of a model whose actions they carry out (`produces_of_implements` in `Wandler/App/Layers.lean`) | proved |
| A database with snapshot isolation as a model: transactions that write every key they read, tried again a limited number of times, are single actions that may fail (`Snapshot.produces_atomic` in `Wandler/App/Snapshot.lean`). Others need not be (write skew, `Wandler/Examples/WriteSkew.lean`). A commit whose outcome the database does not tell, and a read that fails, are in the model | proved |
| The example application over such a database has only histories of its model, so the theorems about authentication, authorization and revocation hold for it (`Wandler/Examples/DocsSnapshot.lean`, and with the tables of `examples/docsdb` `Wandler/Examples/DocsSnap.lean`). A transaction that reads the token and does not write it back gives a history that the model does not have (`Wandler/Examples/DocsWriteSkew.lean`) | proved |
| Specifications of the operations of a database with snapshot isolation against the model (`Wandler/SnapKv/Specs.lean`), and `Begin` and `Commit` as the actions of `Snapshot.Step` (`Snapshot.wp_begin`, `Snapshot.wp_commit` in `Wandler/SnapKv/App.lean`) | proved |
| The handlers of the same application on that database (`examples/docssnap/`) run the transactions of the model, each tried up to four times (`isServer_isHandler`, `wp_New` in `Wandler/Examples/DocsSnapProof.lean`) | proved |
| **Every execution of the program `cmd/docs`**: each request gets at most one response, the history is one of the model, it does not panic, the document is shown only after a login with the right password, and a token is of no use for reading after a logout (`Wandler/Examples/DocsServer.lean`) | proved |
| **Every execution of the program `cmd/docsdb`**, whatever its database holds when it starts: the same, for the model with the passwords, documents, readers and sessions that the database holds then (`Wandler/Examples/DocsDbServer.lean`) | proved |
| **Every execution of the program `cmd/docssnap`**, whose database has snapshot isolation: the same (`Wandler/Examples/DocsSnapServer.lean`) | proved |

So one program is verified from `main` to the bytes on the network. The theorems in the last row do
not mention Iris. This is one of them, where `Execution` is the operational semantics of Go and
`httpOf` reads the HTTP history off the bytes received and sent:

```lean
theorem plan_needs_alice (execution : Execution program history threads machine)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (sent : httpOf history = before ++ .resp requestId response :: after)
    (shown : response.body = ascii "The plan is secret.\n") :
    ∃ (loginId : ReqId) (login : Wandler.Request), .req loginId login ∈ before ∧
      login.method = ascii "POST" ∧ login.target = ascii "/login/alice" ∧
      login.body = ascii "a-secret"
```

It is about bodies. The model lets the server choose any unused token, so it does not say that a
token tells nothing about the document (`login_may_return_content`).

## Layout

| Path | |
|---|---|
| `wandler.go`, `message.go` | the server and the HTTP/1.1 parser |
| `tcp/` | the network, trusted |
| `kv/` | a database of keys and values with transactions, trusted. `kv/store` has the interface to a database, and implementations in memory and on `database/sql` |
| `snapkv/` | the same for a database with snapshot isolation, trusted. `snapkv/store` has the interface to a database, and an implementation in memory |
| `examples/docs/`, `cmd/docs/` | an application where users log in to read and share documents, and a program that serves it |
| `examples/docsdb/`, `cmd/docsdb/` | the same application with all its data in the database, and a program that serves it |
| `examples/docssnap/`, `cmd/docssnap/` | the same application on a database with snapshot isolation, and a program that serves it |
| `Wandler/Http/` | what bytes mean: messages, histories, well-formedness. Plain Lean |
| `Wandler/Net/` | the model of the network, and its Iris specifications |
| `Wandler/Kv/` | the model of the database, its Iris specifications, and the rule for applications that keep their state in it |
| `Wandler/SnapKv/` | the model of the database with snapshot isolation, its Iris specifications, and its operations as actions of `Snapshot.app` |
| `Wandler/Framework/` | `Contract`, the interface between the framework and an application, and the framework's invariant |
| `Wandler/App/` | models of applications: the definitions and what holds for every model, in plain Lean, their contract, and what a proof in Iris says of executions; models in two layers, and a database with snapshot isolation as the lower one |
| `Wandler/Examples/` | the model of that application, the proofs that the handlers of its versions follow it, and the theorems about the programs; the same model over a database with snapshot isolation, and write skew |
| `Wandler/Spec/` | the specification of `Serve` |
| `Wandler/Proof/` | the proofs about the Go code |
| `Wandler/Code/`, `Wandler/GeneratedProof/` | generated from the Go code; do not edit |

To review the specification, read `Wandler/Http/History.lean`, `Wandler/Net/Impl.lean`,
`Wandler/Framework/Contract.lean` and `Wandler/Spec/Serve.lean`, in this order. For applications,
read `Wandler/App/Model.lean`, the statement of `ofApp_good` in `Wandler/App/Contract.lean`, and
`Wandler/Examples/Docs.lean`. For the program, read `Execution` in `Wandler/App/Adequacy.lean` and the
last section of `Wandler/Examples/DocsServer.lean`. For the database, read `Wandler/Kv/Impl.lean`,
the statements of `wp_kvCommit` in `Wandler/Kv/Specs.lean` and `App.wp_commitTxn` in
`Wandler/Kv/App.lean`, `Stores` in `Wandler/Examples/DocsDb.lean`, and the last section of
`Wandler/Examples/DocsDbServer.lean`. For the database with snapshot isolation, read
`Snapshot.Step` and the statement of `Snapshot.produces_atomic` in `Wandler/App/Snapshot.lean`,
`Wandler/SnapKv/Impl.lean`, the transactions in `Wandler/Examples/DocsSnap.lean`, and the last
section of `Wandler/Examples/DocsSnapServer.lean`.

## Limits

The HTTP is a subset of HTTP/1.1: bodies have a `Content-Length`, and `Transfer-Encoding`, `HEAD`
and `CONNECT` get a 400. Handlers cannot stream a response, and `Content-Length` and `Connection`
are the server's to write. There are no timeouts. All theorems are about safety: a server that never answers satisfies them.

Trusted: Lean, goose and Perennial's model of Go, the Go toolchain, that `tcp/tcp.go` does
nothing that `Wandler/Net/Impl.lean` does not allow, and the models of `random` and `fail` in
`cmd/docs/main.go`. That tokens are hard to guess is not in the model.

For a program that uses the database, also: that `kv/` and the database behind it do nothing
that `Wandler/Kv/Impl.lean` does not allow, and for `cmd/docsdb` the models of `halt` and
`connect` in its `main.go`. That asks the database to be strict serializable
and to keep what it has committed; `kv/store/sql.go` says which settings of which databases do. The
model has no crash, no other program that writes to the database, and no weaker isolation.

For a program that uses the database with snapshot isolation, instead: that `snapkv/` and the
database behind it do nothing that `Wandler/SnapKv/Impl.lean` does not allow, and for
`cmd/docssnap` the models of `halt` and `connect` in its `main.go`. That asks the database to take
the snapshot of a transaction when it begins, with every commit that was made before, and to refuse
a commit when a transaction that committed since has written one of the same keys.
`snapkv/store` has only a database in memory: one on `database/sql` is not written.

`cmd/docsdb` and `cmd/docssnap` answer 403 when the database fails, the second after it has tried
four times, and stop when the database cannot say whether it committed a transaction: the model of
the application has no response for a request whose action may or may not have happened.

## Building

```sh
lake build                    # check the proofs; the first time also builds part of Perennial
scripts/translate.sh          # after changing Go code: regenerate the Lean translation
lake build model              # the Lean definitions as a program, for the Go tests
WANDLER_MODEL=$PWD/.lake/build/bin/model go test .
```

[perennial]: https://github.com/mit-pdos/perennial
