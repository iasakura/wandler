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
* the response leaves after the handler has returned, to a request that has arrived, and at most
  once;
* the server sends nothing else.

This much does not depend on the version of HTTP (`Wf`, `Contract`). The server speaks HTTP/1.1,
where a response belongs to a request by its position, so it also promises:

* for the requests of one connection the handler is called in their order, and never before the
  response to the request before has left (`InTurn`);
* the response goes to the oldest unanswered request of its connection (`InOrder`).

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

What a request and a response are is not said by a parser. It is said by two relations between
bytes and syntax trees, `IsRequest` and `IsResponse`, with one definition for each rule of RFC 9112,
to be read beside the RFC. The functions that `httpOf` uses are proved to read exactly the messages
of these relations that Wandler supports.

## Status

| | |
|---|---|
| Where a message ends does not depend on how TCP cuts the stream (`parse_append_done`, `parse_append_bad`) | proved |
| The parsers read exactly the requests of RFC 9112 that Wandler supports, and the responses that the specification understands (`parseRequest_done`, `parseRequest_bad`, `parseResponse_done` in `Wandler/Http/Agree.lean`); what the server writes for a response is that response, by the RFC (`render_isResponse`) | proved |
| A message of RFC 9112 is read in one way: its bytes have one syntax tree, and a message that says where it ends is not the start of another (`isRequest_unique`, `isRequest_prefix`, `isResponse_unique`, `isResponse_prefix` in `Wandler/Http/Unique.lean`) | proved |
| A response the framework writes, with the header fields the handler added, reads back as itself (`parseResponse_render`) | proved |
| Clients cannot make a history ill-formed (`wf_recv`) | proved |
| What is read from any bytes is in the order of HTTP/1.1 (`inOrder_httpOf`). With `Wf`, this says that a response goes to the oldest unanswered request of its connection (`wf_inOrder_iff`) | proved |
| HTTP/2 frames, as relations that follow RFC 9113 rule by rule (`Wandler/Http/H2/Frame.lean`): bytes are at most one frame, a frame has a layout or one of the errors of layout that the RFC names, and what a sender writes is read back (`Wandler/Http/H2/FrameFacts.lean`) | proved |
| HTTP/2 messages and connections: which fields are a request or a response, the state of a connection, what each frame of the client does to it, and which frames a server may send (`Wandler/Http/H2/Message.lean`, `Connection.lean`) | defined, for review. The server does not speak HTTP/2 yet |
| In every state of an HTTP/2 connection, exactly one thing happens for each frame of the client: some rule applies, and all rules that apply agree (`receive_receives`, `Receives.unique` in `Wandler/Http/H2/ConnectionFacts.lean`). What the server may send is determined too (`Sends.unique`) | proved |
| The HTTP history of connections that speak HTTP/2, read off the bytes received and sent (`h2Of` in `Wandler/Http/H2/History.lean`) | defined, for review |
| The history of HTTP/2 connections is well-formed exactly if the server has not sent what it may not send. No client can make it ill-formed, and a frame that `Sends` allows keeps it well-formed (`wf_recv`, `wf_send`, `wf_h2Of_iff`, `wf_send_frame` in `Wandler/Http/H2/HistoryFacts.lean`) | proved |
| HPACK as the header compression of the HTTP/2 rules (`hpack`, `hpack_unique` in `Wandler/Http/H2/Hpack.lean`), and an exchange from octets to the HTTP history: the request of RFC 7541, C.3.1, and the response of C.5.1 (`exchange` in `Wandler/Http/H2/HpackTests.lean`) | proved |
| The requests and the responses of HTTP/2 are read by functions that compute the relations (`readRequest_iff`, `readResponse_iff` in `Wandler/Http/H2/ReadMessage.lean`) | proved |
| The HTTP history of HTTP/2 connections can be run on octets: `h2Run` is `h2Of` with HPACK, as a program (`h2Run_eq` in `Wandler/Http/H2/Run.lean`). What the server may send is a function too (`sendPiece_iff` in `Wandler/Http/H2/Send.lean`) | proved |
| For HTTP/2: the meaning of a block of compressed header fields (HPACK, RFC 7541) is a relation, `IsFieldBlock`. A block has at most one meaning (`IsFieldBlock.unique`), a decoder in Lean finds it (`decode_iff`), and what an encoder in Lean writes reads back as itself (`encode_ok`). The Go code does not use this yet | proved |
| Specifications of the network operations against the model (`Wandler/Net/Specs.lean`) | proved |
| Accepting, receiving, taking a request to the handler, responding and closing keep the framework's invariant, and pass `queued`, `pre` and `post` between it and the connection (`Wandler/Framework/Steps.lean`) | proved |
| What the invariant gives at any moment (`httpInv_good`), and an example application (`pure_good`) | proved |
| Any application can give its handlers the fact that every earlier request of the connection has its response (`OrderedContract.withEarlierDone`) | proved |
| The Go parser and printer compute the Lean ones (`Wandler/Proof/Parse.lean`, `Wandler/Proof/Render.lean`) | proved |
| **`Serve` meets its specification** (`Wandler/Spec/Serve.lean`): for every application, it keeps the framework's invariant and does not panic (`wp_Serve`) | proved |
| Specifications of `WriteHeader`, `AddHeader`, `ValidHeader`, `Write` and `HandlerFunc`, and of `Match` and `Cookie`, for the proofs of handlers (`Wandler/Proof/Writer.lean`, `Wandler/Proof/Request.lean`) | proved |
| Every history of a server with the contract of a model is one that the model produces (`ofApp_good`) | proved, from the framework's invariant |
| The contract of a model, and what holds for every model, do not use the order of HTTP/1.1: they need `Wf` only, which also holds where responses leave in any order, as in HTTP/2 (`Contract.ofApp`, `Wandler/App/Facts.lean`) | proved |
| Authentication, authorization and revocation in the model of an example application (`Wandler/Examples/Docs.lean`) | proved |
| The handlers of the example (`examples/docs/`) follow its model, for any passwords, documents and source of tokens (`isServer_isHandler`, `wp_New` in `Wandler/Examples/DocsProof.lean`) | proved |
| A program that is proved in Iris to serve a model behaves, in every execution, as the model (`App.adequacy` in `Wandler/App/Adequacy.lean`) | proved |
| **Every execution of the program `cmd/docs`**: each request gets at most one response, the history is one of the model, it does not panic, the document is shown only after a login with the right password, and a token is of no use for reading after a logout (`Wandler/Examples/DocsServer.lean`) | proved |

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
| `examples/docs/`, `cmd/docs/` | an application where users log in to read and share documents, and a program that serves it |
| `Wandler/Http/` | what bytes mean: messages, histories, well-formedness. Plain Lean |
| `Wandler/Http/Abnf.lean`, `Rfc3986.lean`, `Rfc9110.lean`, `Rfc9112.lean`, `Supported.lean` | what an HTTP/1.1 message is, rule by rule as in the RFCs, and which messages Wandler does not read |
| `Wandler/Http/H2/` | HTTP/2: frames, messages and connections, next to RFC 9113. Plain Lean |
| `Wandler/Http/Hpack/` | what a compressed block of header fields means in HTTP/2, with a decoder and an encoder. `scripts/hpack_tables.py` takes the tables and the examples from the text of the RFC |
| `Wandler/Net/` | the model of the network, and its Iris specifications |
| `Wandler/Framework/` | `Contract`, the interface between the framework and an application, and the framework's invariant |
| `Wandler/App/` | models of applications: the definitions and what holds for every model, in plain Lean, their contract, and what a proof in Iris says of executions |
| `Wandler/Examples/` | the model of that application, the proof that its handlers follow it, and the theorems about the program |
| `Wandler/Spec/` | the specification of `Serve` |
| `Wandler/Proof/` | the proofs about the Go code |
| `Wandler/Code/`, `Wandler/GeneratedProof/` | generated from the Go code; do not edit |

To review the specification, read `Wandler/Http/History.lean`, `Wandler/Net/Impl.lean`,
`Wandler/Framework/Contract.lean` and `Wandler/Spec/Serve.lean`, in this order. For what a message
is, put RFC 9112 beside `Wandler/Http/Rfc9112.lean` (and RFC 3986 and RFC 9110 beside the files with
their numbers), then read `Wandler/Http/Supported.lean` and the statements of the theorems in
`Wandler/Http/Agree.lean` and `Wandler/Http/Unique.lean`. The parsers in `Wandler/Http/Message.lean`
and their proofs need no review. For applications,
read `Wandler/App/Model.lean`, the statement of `ofApp_good` in `Wandler/App/Contract.lean`, and
`Wandler/Examples/Docs.lean`. For the program, read `Execution` in `Wandler/App/Adequacy.lean` and the
last section of `Wandler/Examples/DocsServer.lean`. For compressed header fields, read
`Wandler/Http/Hpack/Spec.lean` next to RFC 7541.

## Limits

The HTTP is a subset of HTTP/1.1: bodies have a `Content-Length`, and `Transfer-Encoding`, `HEAD`,
`CONNECT` and hosts in brackets (IPv6 addresses, in `Host` or in the target) get a 400. `Supported`
in `Wandler/Http/Supported.lean` lists every valid request that is refused. Handlers cannot stream a response, and `Content-Length` and `Connection`
are the server's to write. There are no timeouts. All theorems are about safety: a server that never answers satisfies them.

Trusted: Lean, goose and Perennial's model of Go, the Go toolchain, that `tcp/tcp.go` does
nothing that `Wandler/Net/Impl.lean` does not allow, and the models of `random` and `fail` in
`cmd/docs/main.go`. That tokens are hard to guess is not in the model.

## Building

```sh
lake build                    # check the proofs; the first time also builds part of Perennial
scripts/translate.sh          # after changing Go code: regenerate the Lean translation
lake build model              # the Lean definitions as a program, for the Go tests
WANDLER_MODEL=$PWD/.lake/build/bin/model go test .
```

[perennial]: https://github.com/mit-pdos/perennial
