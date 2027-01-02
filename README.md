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
}), wandler.Config{})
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

The state may also change without a request, in the ways that the model allows (`environment`). That
the server's own changes are among them is proved, with the rule `App.commitEnvironment`. That the
changes of another program are, such as an administrator's, is an assumption.

A handler may ask other servers. In the model such a call is two actions of the request, its start and
its end, and other requests act between them (`App.withCalls`). What the other server does is not in
the model: it may give any answer, or none.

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
| The parsers read exactly the requests of RFC 9112 that Wandler supports, and the responses that the specification understands, which have a `Content-Length` or, if the client speaks HTTP/1.1, are in chunks (`Understood`, `parseRequest_done`, `parseRequest_bad`, `parseResponse_done` in `Wandler/Http/Agree.lean`); what the server writes for a response is that response, by the RFC (`render_isResponse`) | proved |
| A request that a server with larger limits would serve is refused with 431 or 413, and only if one of the limits that the answer names is in its way (`parseRequest_why` in `Wandler/Http/Agree.lean`) | proved |
| A message of RFC 9112 is read in one way: its bytes have one syntax tree, and a message that says where it ends is not the start of another (`isRequest_unique`, `isRequest_prefix`, `isResponse_unique`, `isResponse_prefix` in `Wandler/Http/Unique.lean`) | proved |
| A response the framework writes, with the header fields the handler added, reads back as itself, with a `Content-Type` where the handler chose none (`parseResponse_render`) | proved |
| The same for a response whose body it sends in chunks, however the body is cut into them (`renders_chunks` in `Wandler/Http/Chunks.lean`) | proved |
| A response has one `Date` field, the time that the clock showed, in the format of RFC 9110 (`render_date` in `Wandler/Http/DateAgree.lean`, `httpDate_imfFixdate` in `Wandler/Http/DateFacts.lean`) | proved |
| Clients cannot make a history ill-formed (`wf_recv`) | proved |
| What is read from any bytes is in the order of HTTP/1.1 (`inOrder_httpOf`). With `Wf`, this says that a response goes to the oldest unanswered request of its connection (`wf_inOrder_iff`) | proved |
| The history with the parts of responses (`streamOf` in `Wandler/Http/Stream.lean`): when the head of a response has left, and when bytes of its content have left, also for a response that never becomes complete. Without the parts it is the history of whole messages (`wholeOf_streamOf`), it shows of a response what is read of it off the bytes (`seen_streamOf`), a complete response is its head and the content that left before it (`parts_agree`), and the parts are in the order of HTTP/1.1 (`partsInOrder_streamOf`), for any bytes (`Wandler/Http/StreamFacts.lean`) | proved |
| The history with the requests that are arriving (`uploadsOf` in `Wandler/Http/Uploads.lean`), for servers of HTTP/1.1 that read a body while it arrives: when bytes of a request have arrived that is not complete, and when parts of a response to such a request have left. Without these events it is `streamOf`, for a server that sends nothing it may not send (`streamIn_uploadsOf` in `Wandler/Http/UploadsFacts.lean`). What is read of a request that is arriving is the beginning of the request that it becomes, however the stream is cut (`arrivedIn_grows` in `Wandler/Http/UploadsSteps.lean`) | proved |
| The same history for a server whose connections speak HTTP/1.1 or HTTP/2 (`uploadsAllOf` in `Wandler/Http/VersionsUploads.lean`). Over HTTP/2, when the server begins to answer a request that is arriving, the rest of it is discarded: a request either becomes complete, or has such an early answer. The history can be run on octets (`uploadsAllRun_eq` in `Wandler/Http/VersionsUploadsRun.lean`) | defined, for review |
| For HTTP/2: the meaning of a block of compressed header fields (HPACK, RFC 7541) is a relation, `IsFieldBlock`. A block has at most one meaning (`IsFieldBlock.unique`), a decoder in Lean finds it (`decode_iff`), and what an encoder in Lean writes reads back as itself (`encode_ok`) | proved |
| The Go package `hpack` does the same: its decoder accepts a block exactly if the specification does, and returns what the block says. If that is larger than the limit of the caller, it says so instead, and its table is still right for the next block, so that a server can refuse the request and keep the connection. Its encoder writes the block of the Lean one (`Wandler/Proof/Hpack.lean`) | proved |
| HTTP/2 frames, as relations that follow RFC 9113 rule by rule (`Wandler/Http/H2/Frame.lean`): bytes are at most one frame, a frame has a layout or one of the errors of layout that the RFC names, and what a sender writes is read back (`Wandler/Http/H2/FrameFacts.lean`) | proved |
| The Go package `h2` reads and writes these frames. Its reader gets octets in any pieces, and each call of `Next` does one step of the specification: the frame, or the error of its layout, or the field block that HEADERS and CONTINUATION frames make (`wp_Reader_Next` in `Wandler/Proof/H2.lean`). A frame that is too long and a field block over the limit of the server end the connection. The steps together are what `receive` reads (`Reading.readAll_step` in `Wandler/Http/H2/Step.lean`), and a field block that the package writes is read as one block (`wp_EncodeBlock`, `Reading.send_block` in `Wandler/Http/H2/Block.lean`) | proved |
| HTTP/2 messages and connections: which fields are a request or a response, the state of a connection, what each frame of the client does to it, and which frames a server may send (`Wandler/Http/H2/Message.lean`, `Connection.lean`). A server may send 100 Continue to a client that may wait for it, also after the content has arrived, which it may not know yet. The state has a side that only the client's frames change and a side that only the server's frames change, so that a server that has not yet read what has arrived can still tell what it may send. For that, the rules are more lenient than RFC 9113 in five places, which `Connection.lean` lists. Of the error codes they check those on which a client acts: REFUSED_STREAM and the last stream of GOAWAY, after which it sends a request again, and NO_ERROR in RST_STREAM, by which the server stops a request that it has answered before the request ended. They do not check which code names an error of the client | defined, for review |
| In every state of an HTTP/2 connection, exactly one thing happens for each frame of the client: some rule applies, and all rules that apply agree (`receive_receives`, `Receives.unique` in `Wandler/Http/H2/ConnectionFacts.lean`). What the server may send is determined too (`Sends.unique`) | proved |
| The rules of an HTTP/2 connection are made for a server that has not yet read what has arrived: what it may send does not become less when a frame of the client arrives (`Sends.stable`), whether a frame of the client is a connection error does not depend on what the server has sent, and a frame that the server reads after it has sent something completes the request that arrived, or none (`Receives.after_send` in `Wandler/Http/H2/Stable.lean`) | proved |
| The HTTP history of connections that speak HTTP/2, read off the bytes received and sent, for a server with given limits (`h2Of` in `Wandler/Http/H2/History.lean`). A message that is too long is refused with the reason as soon as that is clear, as in HTTP/1.1. HTTP/2 has no bytes of a head, so the limit is on the size of the header fields as RFC 9113, 6.5.2 counts it, with 32 bytes for each field. A trailer section has the same limit, by itself | defined, for review |
| The reason that a server gives for a refusal in HTTP/2 is right: if it is a limit, then only servers with a larger one get a request from the same bytes on that stream, and if it is not, none does (`h2Of_why` in `Wandler/Http/H2/Why.lean`) | proved |
| A server of HTTP/2 that is behind its client, which is how a Go program reads a connection: what it may send by what it has read, it may send (`Behind.receive`, `Behind.step`, `Behind.send` in `Wandler/Http/H2/Behind.lean`). It need not remember all streams: some numbers, and what it has not finished, are enough (`Serial.Agrees` in `Wandler/Http/H2/Serial.lean`, `Wandler/Http/H2/SerialSend.lean`). Once a handler has got the request of a stream (`Progress.handling`), such a server does not refuse the stream any more (`Serial.Agrees.sendReset`). Reading, taking a request and sending on such a connection keep the framework's invariant (`ownHttp2` in `Wandler/Framework/StepsH2.lean`, `Wandler/Proof/TcpH2.lean`) | proved |
| The history of HTTP/2 connections is well-formed exactly if the server has not sent what it may not send. No client can make it ill-formed, and a frame that `Sends` allows keeps it well-formed (`wf_recv`, `wf_send`, `wf_h2Of_iff`, `wf_send_frame` in `Wandler/Http/H2/HistoryFacts.lean`) | proved |
| HPACK as the header compression of the HTTP/2 rules (`hpack`, `hpack_unique` in `Wandler/Http/H2/Hpack.lean`), and an exchange from octets to the HTTP history: the request of RFC 7541, C.3.1, and the response of C.5.1 (`exchange` in `Wandler/Http/H2/HpackTests.lean`) | proved |
| The requests and the responses of HTTP/2 are read by functions that compute the relations (`readRequest_iff`, `readResponse_iff` in `Wandler/Http/H2/ReadMessage.lean`) | proved |
| In HTTP/2, what Wandler writes for a response is read as what a client gets of it: the response, or for a `HEAD` request the response without its content. A response with the status 204 or 304 has no content and no `content-length` (`isResponse_responseSection` in `Wandler/Http/H2/ReadMessage.lean`) | proved |
| The Go code for the messages of HTTP/2 (`h2message.go`). `readH2Request` makes a request from decoded header fields and content, or returns the status that refuses them, as `readRequest` does (`wp_readH2Request` in `Wandler/Proof/H2Message.lean`). `isH2Trailer` says whether fields are a trailer section (`wp_isH2Trailer`), and `h2ExpectsContinue` whether the client may wait for 100 Continue (`wp_h2ExpectsContinue`). `h2ResponseFields` writes the header section of a response, with `date` (`wp_h2ResponseFields`), and a client reads the same response of it as without (`isResponse_datedSection` in `Wandler/Http/H2/DatedSection.lean`) | proved |
| The HTTP history of HTTP/2 connections can be run on octets: `h2Run` is `h2Of` with HPACK, as a program (`h2Run_eq` in `Wandler/Http/H2/Run.lean`). What the server may send is a function too (`sendPiece_iff` in `Wandler/Http/H2/Send.lean`) | proved |
| The definitions of HTTP/2 and HPACK agree with an implementation that has nothing to do with Wandler. A client and the server of Go's `net/http` speak HTTP/2, and `h2Run` reads from their octets the requests that the handler got and the responses that the client got (`h2interop_test.go`). Of octets that a client may not send, `h2Run` says what that server does with them, and the test lists where the two differ and what the RFC asks for (`h2malformed_test.go`). Of frames that `h2Run` lets a server send, the client reads the same responses as `h2Run`. The test also lists the frames of which it is known that `h2Run` allows them and the RFC does not (`h2sends_test.go`) | tested, with `model` |
| The server passes 129 of the 147 cases of [h2spec](https://github.com/summerwind/h2spec) 2.6.0, a conformance test for RFC 7540 that has nothing to do with Wandler. `scripts/h2spec.txt` lists the other 18, and says for each why RFC 9113 allows what the server does: in 15 of them it answers a malformed request with a 400 before the stream closes, where h2spec waits for a reset. `scripts/h2spec.sh` fails if other cases pass or fail | tested |
| The HTTP history of a server whose connections speak HTTP/1.1 or HTTP/2, each as its client chooses with its first octets (`versionOf`, `historyOf` in `Wandler/Http/Versions.lean`) | defined, for review |
| The same history with the parts of responses that are not complete (`streamAllOf` in `Wandler/Http/VersionsStream.lean`). Over HTTP/2 a part is what a HEADERS frame or a DATA frame shows by the rules of the connection (`H2.partEvent` in `Wandler/Http/H2/Stream.lean`) | defined, for review |
| Without the parts, it is the history of whole messages (`wholeOf_streamAllOf` in `Wandler/Http/VersionsStreamFacts.lean`). On octets it can be run (`streamAllRun_eq` in `Wandler/Http/VersionsStreamRun.lean`), and the checked examples are in `Wandler/Http/VersionsStreamTests.lean` | proved |
| In the history of a server of both versions, the events of a connection are what `httpOf` or `h2Of` reads of that connection alone, and the history is well-formed exactly if that of each connection is. No client can make it ill-formed (`historyOf_conn`, `historyOf_single`, `wf_iff_conns`, `wf_historyOf_snoc`, `wf_historyOf_single`, `wf_historyOf_recv` in `Wandler/Http/VersionsFacts.lean`). It can be run on octets (`historyRun_eq` in `Wandler/Http/VersionsRun.lean`) | proved |
| A handler finds the path and the host of a request in one place, however the client names them: `Target` is a path or `*`, and there is exactly one field `host`, with a host and maybe a port (`parseRequest_forHandler` for HTTP/1.1 and `H2.forHandler` for HTTP/2, in `Wandler/Http/VersionsRequest.lean`) | proved |
| Specifications of the network operations against the model (`Wandler/Net/Specs.lean`) | proved |
| Specifications of the operations on connections that a program opens to other servers, `tcp.Dial` and the functions beside it, against their model (`Wandler/Dial/Specs.lean`). The model has a history of its own for them. What is sent and received there is no request and no response of the server (`httpOf_of_dialed`), and a program that is proved to serve a model does so whatever happens there (`App.adequacy_dial`, both in `Wandler/Dial/Adequacy.lean`) | proved |
| Accepting, receiving, taking a request to the handler, responding and closing keep the framework's invariant, and pass `queued`, `pre` and `post` between it and the connection (`Wandler/Framework/Steps.lean`) | proved |
| What the invariant gives at any moment (`httpInv_good`), and an example application (`pure_good`) | proved |
| Any application can give its handlers the fact that every earlier request of the connection has its response (`OrderedContract.withEarlierDone`) | proved |
| The Go parser and printer compute the Lean ones, and the parser does so however the stream is cut into reads (`Wandler/Proof/Parse.lean`, `Wandler/Proof/Reader.lean`, `Wandler/Proof/Render.lean`) | proved |
| **`Serve` meets its specification** (`Wandler/Spec/Serve.lean`): for every application, it keeps the framework's invariant and does not panic (`wp_Serve`), and when it returns, no handler is running (`wp_Serve_returns`). The invariant is about what clients see: what the handlers answer, with a `Content-Type` where they chose none, and the responses to `HEAD` requests sent without their bodies (`OrderedContract.onWire` in `Wandler/Framework/Wire.lean`) | proved |
| **A handler may send its response in parts** with `ResponseWriter.Flush`. `Serve` also meets a specification for such handlers (`Serve.stream_spec` in `Wandler/Spec/Serve.lean`, `wp_Serve_stream`): for every application, it keeps an invariant about the history with the parts of responses, so the application can say at any moment what clients may have of a response whose handler is still running (`StreamContract` and `streamInv_good` in `Wandler/Framework/Contract.lean`). `Serve` for handlers that do not call `Flush` is a case of it. `ServeAll` meets the same specification for the history of both versions (`ServeAll.stream_spec` in `Wandler/Spec/ServeAll.lean`, `wp_ServeAll_stream`; `PartsContract` in `Wandler/Framework/PartsContract.lean`, `streamInvAll_good` in `Wandler/Framework/All.lean`), where the parts of several responses on a connection of HTTP/2 may be mixed. Over HTTP/2 a client says how much may leave, and `Flush` returns when the whole part has left: until then the connection has what permits it to send the response, and the handler gets it back (`Turn` in `Wandler/Proof/H2Conn/Turn.lean`, `wp_ResponseWriter_Flush_http2` in `Wandler/Proof/H2Conn/Flush.lean`). The theorems do not say that `Flush` returns | proved |
| `Flush` over HTTP/2: each part arrives while the handler runs, and other responses on the connection go on. A handler in `Flush` goes on with false if the client resets the stream, goes away, or lets nothing leave for more than a minute, and if the server stops (`h2flush_test.go`) | tested |
| **A handler may read the body of a request while it arrives**, if the program calls `ServeUploads` (`upload.go`). It gets the request when the head has arrived, reads the body with `Upload.Read`, and may answer before it has read all. `ServeUploads` meets its specification (`ServeUploads.spec` in `Wandler/Spec/Uploads.lean`, `wp_ServeUploads`): for every application, it keeps an invariant about the history with the requests that are arriving (`UploadContract` and `uploadInv_good` in `Wandler/Framework/Uploads.lean`) and does not panic. What the handler has read when `Read` says that nothing more follows is the whole body of the request in the history; before, it is the beginning of what has arrived. `ServeUploads` is for HTTP/1.1, and nothing changes for programs that call `Serve` or `ServeAll` | proved |
| **The same for clients that speak HTTP/1.1 or HTTP/2**, if the program calls `ServeAllUploads` (`versions.go`, `h2upload.go`). The handlers are the same, and are proved as for `ServeUploads`. `ServeAllUploads` meets its specification (`ServeAllUploads.spec` in `Wandler/Spec/UploadsAll.lean`, `wp_ServeAllUploads`): for every application whose contract does not use the order of HTTP/1.1, it keeps the invariant about the history of both versions with the requests that are arriving (`UploadAllContract` and `uploadInvAll_good` in `Wandler/Framework/UploadsAll.lean`) and does not panic, and when it returns, no handler is running | proved |
| Over HTTP/2, a client can send 65,535 octets of a body before the handler reads. After that it can send `Config.MaxWindow` octets more than the handler has read, for `Config.MaxLarge` requests of a connection at the same time, and 65,535 more for the others. A handler that does not read makes only its own client wait, and only for this request (`h2upload_test.go`) | tested |
| **`ServeAll` meets its specification** (`Wandler/Spec/ServeAll.lean`). It is `Serve` for clients that speak HTTP/1.1 or HTTP/2: for every application whose contract does not use the order of HTTP/1.1, it keeps the invariant about the history of both versions (`httpInvAll` in `Wandler/Framework/All.lean`) and does not panic (`wp_ServeAll`), and when it returns, no handler is running (`wp_ServeAll_returns`). On a connection of HTTP/2 it reads the frames, and starts a goroutine for each request, which calls the handler and sends the response: the handlers of a connection run at the same time, and share it under a lock (`h2conn.go`, `wp_serveHTTP2` in `Wandler/Proof/H2Conn.lean`, `linkInv` in `Wandler/Proof/H2Conn/Link.lean`) | proved |
| Specifications of `WriteHeader`, `AddHeader`, `ValidHeader`, `Write` and `HandlerFunc`, and of `Match` and `Cookie`, for the proofs of handlers (`Wandler/Proof/Writer.lean`, `Wandler/Proof/Request.lean`) | proved |
| Every target and every form has one reading or none (`Wandler/Http/Url.lean`), and whatever segments and parameters a client encodes, these are read (`read_encoded_target`, `read_encoded_form` in `Wandler/Http/UrlFacts.lean`) | proved |
| `Header`, `PathSegments`, `Query`, `Form` and `Lookup` compute these readings (`Wandler/Proof/Url.lean`) | proved |
| `PercentEncode`, for the targets of requests to other servers, computes `percentEncode` (`wp_PercentEncode` in `Wandler/Proof/Url.lean`). Whatever its argument is, decoding gives it back, and a path of such segments is one that a request can have (`percentDecode_percentEncode`, `isOriginForm_encodePath` in `Wandler/Http/UrlFacts.lean`) | proved |
| What the octets of a JSON text are, rule by rule as in RFC 8259 (`IsText` in `Wandler/Json/Rfc8259.lean`), and what Wandler makes of it, with its answers where the RFC leaves a choice (`Json.IsText` in `Wandler/Json/Meaning.lean`) | defined, for review |
| A JSON text has one syntax tree and stands for one value (`isText_unique`, `Json.IsText.unique` in `Wandler/Json/Agree.lean`) | proved |
| The Go package `json` reads exactly these texts, up to 128 arrays and objects deep, and returns the value (`wp_Parse` in `Wandler/Proof/Json/Parse.lean`, with `Json.parse_eq_some` in `Wandler/Json/Agree.lean`) | proved |
| What `Encode` writes for a value is a function in Lean (`wp_Value_Encode` in `Wandler/Proof/Json/Encode.lean`). It follows the grammar of RFC 8259 if the numbers in the value do (`Json.encode_grammar`), and is read as the same value if any text stands for that value (`Json.parse_encode` in `Wandler/Json/EncodeFacts.lean`) | proved |
| `json.Body` and `json.Respond`, for handlers that speak JSON, compute `Request.json` and `Response.json`, for models that do (`wp_Body`, `wp_Respond` in `Wandler/Proof/Json/Http.lean`). `json.RespondError` gives `errorResponse`, and `json.ArrayOf` the array whose elements a function gives (`wp_RespondError`, `wp_ArrayOf`) | proved |
| Names, numbers in queries, and pages of lists (package `input`) are what `Wandler/Http/Input.lean` defines: `IsName`, `numberOf`, `textOf`, `Request.page` and `Request.textPage` (`Wandler/Proof/Input.lean`) | proved |
| Where two routes of a `Mux` match a request, the more specific one gets it, and the order of the routes does not matter (`chosenRoute_eq_some`, `routing_perm` in `Wandler/Http/RoutesFacts.lean`) | proved |
| **A `Mux` is a handler if the function of each route handles the requests that go to it** (`isMux_isHandler` in `Wandler/Proof/Mux.lean`). With a model, each route is proved on its own, without mention of the others (`App.mux_isHandler` in `Wandler/App/Mux.lean`) | proved |
| **An `UploadMux` is a handler for `ServeUploads`** if the function of each route handles the requests that go to it, those of `HandleUpload` while the body arrives and those of `Handle` when it is complete (`isUploadMux_isUploadHandler` in `Wandler/Proof/UploadMux.lean`). With a model, each route is proved on its own (`App.servesUploads_of_routes` in `Wandler/App/UploadMux.lean`), and the theorem for a function of `Handle` is the same as with a `Mux`. An `UploadMux` serves with `ServeAllUploads` too, without another proof (`App.wp_ServeAllUploads`) | proved |
| What holds for every execution of a program that calls `ServeUploads`, for every model: clients see what one run of the model produces, and each answer to a request that is not complete is one that the model gives to every request that begins so (`App.ProducesUploads` and `HttpServer.uploads` in `Wandler/App/UploadApp.lean`). The same with a database, its crashes, and any number of processes (`StoredApp.uploads_serve` and `uploads_safe` in `Wandler/App/UploadNodes.lean`). And the same for programs that call `ServeAllUploads`, for the history of both versions (`HttpServer.uploadsAll`, `StoredApp.uploadsAll_serve` and `uploadsAll_safe` in `Wandler/App/UploadNodesAll.lean`) | proved |
| Every history of a server with the contract of a model is one that the model produces (`ofApp_good`), as clients see it (`ofApp_wire_good`) | proved, from the framework's invariant |
| The contract of a model, and what holds for every model, do not use the order of HTTP/1.1: they need `Wf` only, which also holds where responses leave in any order, as in HTTP/2 (`Contract.ofApp`, `Wandler/App/Facts.lean`) | proved |
| Specifications of the database operations against the model (`Wandler/Kv/Specs.lean`), and the rule by which a transaction is one action of a model whose state is in the database (`App.wp_commitTxn` in `Wandler/Kv/App.lean`) | proved |
| A transaction can read a table page by page (`kv.List`, `kv.wp_List` in `Wandler/Proof/Kv.lean`). It commits only if the pages it has read are still the same, so also if nobody has added a key to them (`KvTxn.Current` in `Wandler/Kv/Impl.lean`). Every range of a table has exactly one page (`Wandler/Kv/Pages.lean`) | proved |
| A transaction that only reads (`kv.BeginView`) sees the database as it was at one moment, never fails because of others, and is one action of a model whose state is in the database (`kv.wp_BeginView` in `Wandler/Proof/KvView.lean`, `kv.wp_BeginViewAs` in `Wandler/Service/JobsView.lean`) | proved, from the model of the database |
| Authentication, authorization and revocation in the model of an example application (`Wandler/Examples/Docs.lean`) | proved |
| What clients of a shop with several tenants can rely on, in the model of the example `shop`, which uses a database and asks a payment provider (`Wandler/Examples/Shop.lean`): orders only after a login and not after a logout, one amount and one outcome for each order, `paid` only if the provider said so, and no call of the provider that is not for an order (`Wandler/Examples/ShopHistory.lean`); and that a tenant cannot tell from the answers that there are others (`Wandler/Examples/ShopTenants.lean`) | proved, for the model |
| The handlers of the example (`examples/docs/`) follow its model, for any passwords, documents and source of tokens (`isServer_isHandler`, `wp_New` in `Wandler/Examples/DocsProof.lean`) | proved |
| Users, passwords and sessions for any application with its state in a database (`account/`). The model is `Wandler/Account/Model.lean`. In every run of an application that has it in its own model (`App.HasAccounts`), whoever is taken for a user has the token of a login as this user with a password that fits the text in the database, a name is registered once, and after a logout the token is that of no user. Only somebody who sends a password that fits the text changes it. After that a login needs the new password, or one that fits the same text, and no token from before is that of the user | proved, for the model |
| The handlers of package `account` follow that model in every such application (`ServeLogin_does` and the four others in `Wandler/Proof/Account.lean`), and `account.UserOf` finds the user of a token, inside a transaction of the application (`wp_UserOf`) | proved |
| A page that is made with package `html/` says the same to every reader: its bytes are written by the grammar of `Wandler/Html/Whatwg.lean`, which follows the HTML Standard, and by this grammar they are one document only. So what a user has sent and the application has put in as a text or as the value of an attribute is that text or that value, and no element, attribute or script (`Document.reads` in `Wandler/Html/Encode.lean`, `IsDocument.unique` in `Wandler/Html/Unique.lean`, `Response.html_reads` in `Wandler/Html/Http.lean`). An attribute with a URL never has one with the scheme `javascript` (`IsSafeUrl`, `schemeOf_safe`) | proved |
| The functions of `html/` make these pages (`wp_Element`, `wp_Respond` and the others in `Wandler/Proof/Html.lean`) | proved |
| A form that a page of another site sends changes nothing behind `browser.Guard`: the answer is a 403, and the application takes no action (`wp_Guard` in `Wandler/Proof/Browser.lean`, `Request.isFromOtherSite_of_page` in `Wandler/Http/Browser.lean`). `Request.IsFromPage` says what this takes of a browser: it sends the fields `Origin` and `Sec-Fetch-Site` as the Fetch Standard says | proved |
| A cookie is read by RFC 6265 as the one that the handler has set, with its attributes (`Cookie.reads` in `Wandler/Http/Browser.lean`, `wp_SetCookie`), and a redirection goes to a path of this site (`wp_SeeOther`) | proved |
| A file of `static/` is sent whole, or a 304 tells a client that it has it already, and only if the client has named the tag of this content, or any content, with `*` (`StaticFile.response_cases`, `StaticFile.not_modified_digest` in `Wandler/Http/Static.lean`, `ServeRoute_does` in `Wandler/Proof/Static.lean`) | proved |
| The handlers of an application with the same documents, all its data in a database, and the logins of package `account` (`examples/docsdb/`) follow its model (`Wandler/Examples/DocsDbModel.lean`), for any database (`wp_New` in `Wandler/Examples/DocsDbProof.lean`) | proved |
| The handlers of an application that uses a database and asks another server (`examples/shop/`) follow its model (`Wandler/Examples/Shop.lean`), for any database that holds a state of the model and any source of tokens: a shop where users of several tenants place orders, which a payment provider is asked to charge over its HTTP API. Each transaction is one action of the model, however often it is tried, and each request to the provider one call (`isServer_isHandler`, `wp_New` in `Wandler/Examples/ShopOrderProof.lean`). The goroutines that go on with the orders that wait are jobs of the model (`wp_ResumeAll` in `Wandler/Examples/ShopJobsProof.lean`). The list of the orders is one transaction, whose two pages of the tables are a page of the model (`wp_list` in `Wandler/Examples/ShopListProof.lean`) | proved |
| A program that is proved in Iris to serve a model behaves, in every execution, as the model, with a `Content-Type` where its responses have none, and the responses to `HEAD` requests sent without their bodies (`App.adequacy` in `Wandler/App/Adequacy.lean`; `App.adequacy_database` in `Wandler/Kv/Adequacy.lean` and `App.adequacy_snapshot` in `Wandler/SnapKv/Adequacy.lean` for a program that also uses a database, and `App.adequacy_clock` in `Wandler/App/ClockAdequacy.lean` for one that uses the clock) | proved |
| The same for a server that crashes and starts again, if the state of its model is in the database: the history of all its runs together is what clients see of one of the model (`App.adequacy_database_crash`, from `goose_crash_invariance` in `Wandler/App/CrashInvariance.lean`) | proved |
| The same for several servers that all use one database, each of which may crash and start again: the history of all of them together is what clients see of one of the model (`App.adequacy_database_nodes` in `Wandler/Kv/Nodes.lean`, from `goose_dist_crash_invariance` in `Wandler/App/NodesInvariance.lean`) | proved |
| The same for responses that never become complete, because the connection is lost or the server crashes: whatever has left of a response is the beginning of one that the model could have given when the last of it left (`PartsFit` in `Wandler/Http/Parts.lean`; `App.adequacy_parts`, `App.adequacy_database_parts`, `App.adequacy_database_crash_parts`, `App.adequacy_database_nodes_parts`, `App.adequacy_snapshot_parts`, `App.adequacy_clock_parts` and `App.adequacy_dial_parts`, beside the theorems without `_parts`). For a program that calls `ServeAll`, it is `App.adequacy_parts_all` in `Wandler/App/ServerAll.lean`, for the parts over HTTP/1.1 and HTTP/2 (`streamAllOf`) | proved |
| The same for programs that call `ServeAll`, whose clients speak HTTP/1.1 or HTTP/2: the history is then `historyOf` (`App.adequacy_all` in `Wandler/App/ServerAll.lean`; `App.adequacy_database_all`, `App.adequacy_database_crash_all` and `App.adequacy_database_nodes_all` in `Wandler/Kv/ServerAll.lean`). Each of these comes from the same proof as the theorem for `Serve`, for any `HttpServer` (`Wandler/App/Server.lean`) | proved |
| A program whose handlers send their response in parts is specified by a model as any other (`App`). One run of the model explains all that clients have, also of the responses that are not complete: a part leaves only if the model could give, at once, a response that begins with what the client then has (`App.Shows` and `App.ProducesStream` in `Wandler/App/Parts.lean`; `App.adequacy_stream` in `Wandler/App/ServerStreams.lean`, and `App.adequacy_stream_all` there for a program that calls `ServeAll`) | proved |
| A model with smaller actions has only histories of a model whose actions they carry out (`produces_of_implements` in `Wandler/App/Layers.lean`) | proved |
| A database with snapshot isolation as a model: transactions that write every key they read, tried again a limited number of times, are single actions that may fail (`Snapshot.produces_atomic` in `Wandler/App/Snapshot.lean`). Others need not be (write skew, `Wandler/Examples/WriteSkew.lean`). A commit whose outcome the database does not tell, and a read that fails, are in the model | proved |
| The example application over such a database has only histories of its model, so the theorems about authentication, authorization and revocation hold for it (`Wandler/Examples/DocsSnapshot.lean`, and with its tables `Wandler/Examples/DocsSnap.lean`). A transaction that reads the token and does not write it back gives a history that the model does not have (`Wandler/Examples/DocsWriteSkew.lean`) | proved |
| Specifications of the operations of a database with snapshot isolation against the model (`Wandler/SnapKv/Specs.lean`), and `Begin` and `Commit` as the actions of `Snapshot.Step` (`Snapshot.wp_begin`, `Snapshot.wp_commit` in `Wandler/SnapKv/App.lean`) | proved |
| The handlers of the same application on that database (`examples/docssnap/`) run the transactions of the model, each tried up to four times (`isServer_isHandler`, `wp_New` in `Wandler/Examples/DocsSnapProof.lean`) | proved |
| **Every execution of the program `cmd/docs`**: each request gets at most one response, the history is what clients see of a history of the model, it does not panic, the document is shown only after a login with the right password, and a token is of no use for reading after a logout (`Wandler/Examples/DocsServer.lean`) | proved |
| **Every execution of the program `cmd/docsdb`, with any number of crashes and restarts**, whatever its database holds when it first starts: the same, for the model with the accounts, documents, readers and sessions that the database holds then. A right password is there one that fits the text which the database has for the user, or the text of a later change, which came with a right password. After a change of the password the one from before is of no use, unless it fits the same text as a later one (`Wandler/Examples/DocsDbServer.lean`) | proved |
| **Every execution of several processes of `cmd/docsdb` that use one database**, each with any number of crashes and restarts: the same, for the history of all of them together. So a login at one of them counts at the others, and so does a logout (`Wandler/Examples/DocsDbNodes.lean`) | proved |
| **Every execution of the program `cmd/docssnap`**, whose database has snapshot isolation: the same, without crashes (`Wandler/Examples/DocsSnapServer.lean`) | proved |
| What the theorems about that model need when other things change its state too, such as an administrator (`Wandler/Examples/Docs.lean`, `Wandler/Examples/DocsEnvironment.lean`) | proved, for the model |
| **Every execution of the program `cmd/expiry`**, which stops showing its document by itself: the same as for `cmd/docs`, and after a response that says that the document is gone, every request that arrives is told the same (`Wandler/Examples/ExpiryServer.lean`) | proved |
| **Every execution of the program `cmd/first`**, which calls `ServeAll`: the history of all connections, each in the version of HTTP that its client speaks, is what clients see of a history of the model, it does not panic, and at most one request is told that it is the first (`Wandler/Examples/FirstServer.lean`) | proved |
| **Every execution of the program `cmd/stock`**, an API whose requests and responses are JSON: the same, for its model. The item that a client got with a 201 is in the list of every later `GET`, and each item of a list is as some client described it before. Both say what the bodies are by RFC 8259 (`Wandler/Examples/StockServer.lean`) | proved |
| **Every execution of the program `cmd/docstls`**, which serves the application of `cmd/docs` inside TLS with `tcp.ListenTLS` and `ServeAll`: the same as for `cmd/docs`, for clients of HTTP/1.1 and of HTTP/2. The history has the data inside TLS (`Wandler/Examples/DocsTlsServer.lean`) | proved |
| Models of applications that ask other servers (`App.withCalls` in `Wandler/App/Calls.lean`). For a program that is proved to serve such a model, the HTTP history and the connections that it opened come from one run of the model: the calls of the run are what the program sent there, and the answers are what it received (`App.adequacy_calls` in `Wandler/Dial/CallsAdequacy.lean`) | proved |
| `AskLine` sends a line to another server and returns the line that it answers. For whoever may ask, a request or a job (`mayAsk` in `Wandler/Dial/Asker.lean`), it is the step `Procedure.ask` of the model (`wandler.wp_AskLine` in `Wandler/Proof/AskLine.lean`) | proved |
| **Every execution of the program `cmd/gate`**, which asks another server about the token of each request, on several nodes, each with any number of crashes and restarts. The address of the other server is a setting of the program, and the theorems are for nodes that are started with the same one: the history of all of them together is what clients see of a history of the model for that address; the document is sent only after the other server has said yes, on a connection of that request alone; and no node sends anything to other servers but the tokens of requests that arrived, and only to that address (`Wandler/Examples/GateNodes.lean`, from `App.adequacy_service`; the proof of the program is in `Wandler/Examples/GateServer.lean`) | proved |
| **Requests to other HTTP servers**: the function `Ask` (`httpclient.go`, `httpanswer.go`) does the step `Procedure.askHttp` of a model (`Wandler/App/AskHttp.lean`), so a proof about a handler has one step for the whole call (`wp_Ask` in `Wandler/Proof/HttpClient.lean`) | proved |
| `Ask` uses a TCP connection again only after the other server has answered the request before with one whole response and not a byte more, and goes on with the connection (`LeavesOpen` in `Wandler/Http/KeepAlive.lean`, the condition of `tcp.wp_KeepDialed` in `Wandler/Proof/Keep.lean`). It sends a request a second time only if its method is idempotent, and in the model that is a second call (`Procedure.askHttp`) | proved |
| What `Ask` sends is a request of RFC 9112, and a server reads the same request back (`isRequest_asSent`, `parseRequest_asSent` in `Wandler/Http/AnswerAgree.lean`). What it returns is the response in the bytes that came back: the relation `IsAnswer` says with the rules of RFC 9112 which response that is, also where interim responses come first or the end of the connection is the end of the body (`Wandler/Http/Answer.lean`), and a function that the Go code computes finds it (`readAnswer_iff`, `wp_answerReader_readAnswer` in `Wandler/Proof/HttpBody.lean`) | proved |
| `Ask` works with the server of Go's `net/http`, with responses of each framing, in any pieces, slow, too long, cut off or broken (`httpclient_test.go`) | tested |
| A TCP connection that is used again was not closed by the other server and has nothing on it that was not read, is lent to one request at a time, and never to one for another address, or inside TLS instead of outside. `Ask` sends a request a second time only if nothing came back on a connection that was used before (`tcp/internal/dial/dial_test.go`, `tcp/kept_test.go`, `httpclient_keep_test.go`) | tested |
| `Ask` over TLS gets the response of an HTTPS server that the computer trusts, sends nothing to another, and takes no response for whole that somebody has cut off on the way (`httpclient_tls_test.go`, `cmd/guard/main_test.go`) | tested |
| **Every execution of the program `cmd/guard`**, which asks another HTTP or HTTPS server about the `Authorization` of each request, on several nodes, each with any number of crashes and restarts: the same as for `cmd/gate`. The address of that server and its scheme are settings. The document is sent only after a connection to that address on which a node sent a request of RFC 9112 about these credentials, and on which a response of RFC 9112 with the status 200 came back (`Wandler/Examples/GuardServer.lean`) | proved |
| A service: several servers that use one database and call other servers, each of which may crash and start again. Its machine has the network, the database of `kv/`, `tcp.Dial`, the clocks, the settings of each node and the check of passwords (`ServiceExecution` in `Wandler/Service/Machine.lean`). The state of the application itself is in the database, and a transaction is one of its actions (`ownInDatabase`, `App.wp_commitOwnTxn` in `Wandler/Service/Database.lean`); the rules for calls are the same as without a database. For a program that is proved with these invariants, the HTTP history of all the servers and all their runs together, and the connections that all of them opened, come from one run of the model (`App.adequacy_service` in `Wandler/Service/Adequacy.lean`, and `App.adequacy_service_all` for programs that call `ServeAll`) | proved |
| Settings, and servers that do not all run the same program. A program reads the settings that its process was started with, by name (`settings/`, `wp_Get` in `Wandler/Proof/Settings.lean`), and a theorem about it says for which settings it holds: the model may depend on them, such as on the address of a server that the program asks. The nodes of a service may run different programs, with different settings, if each of them is proved with the same invariants, which is what an update of one process at a time needs (`ServiceExecutionOf`, `App.adequacy_service_of`) | proved |
| Passwords that the database does not have. It keeps a text that was made from the password (`secret/`), and `secret.Fits` says whether a password fits a text. In the model that is a function of the two strings of which nothing else is known (`Secret.fits` in `Wandler/Secret/Impl.lean`, `wp_Fits` in `Wandler/Proof/Secret.lean`). So in a theorem about the shop, the right password of a user is one that fits the text in the database (`FitsStored` in `Wandler/Examples/ShopStores.lean`) | proved |
| The password from which a text was made fits it, and others do not. How long that takes does not depend on the password. The text is PBKDF2 as others compute it (`secret/secret_test.go`) | tested |
| The shop's database does not have the tokens of its sessions either, but their digests (`secret.Digest`, SHA-256). In the model the digest is a function of the token of which nothing else is known (`Secret.digest`), and two tokens may have the same one. The theorems about the shop hold all the same, without an assumption: one digest belongs to one login, so whoever got a token is the user as whom it acts (`same_session` and `issued_once` in `Wandler/Examples/ShopFacts.lean`) | proved |
| Jobs: what a server does without a request, such as sending what it has stored. In a model a job is a procedure, as the work of a request is, and the state has the jobs that were started (`App.withJobs` in `Wandler/App/Jobs.lean`). A step of a job is a change of the state without a request, so the runs and the histories of a model are what they were. If no request and no job starts a call that is not allowed, no such call is made (`App.Run.calls_allowed`). In proofs, a thread has what is left of its job, and the rules for the calls of requests have their like for jobs (`App.startJob`, `App.wp_startJobCall`, `App.commitOwnJob` in `Wandler/Service/Jobs.lean`). For a program that is proved with the invariant of the jobs, the theorem about services holds, for the threads and the connections of jobs too (`App.adequacy_service_jobs` in `Wandler/Service/JobsAdequacy.lean`). Where the application keeps its own state in the database, a transaction is an action of a request or of a job (`App.wp_commitTxnAs` in `Wandler/Service/JobsDatabase.lean`, `App.adequacy_service_jobs_database`). The rules for the Go functions are for both, too: `kv.wp_GetAs` and `kv.wp_CommitAs` in `Wandler/Service/JobsKv.lean`, and `wandler.wp_AskLine` in `Wandler/Proof/AskLine.lean`. Who goes on with an answer, a request or a job, has started the call itself, and every call was started by one of them (`App.Run.asked_by`, `App.Run.caller_by` in `Wandler/App/JobFacts.lean`) | proved |
| **Every execution of the program `cmd/herald`**, which starts a thread that tells another server that it is up, on several nodes, each with any number of crashes and restarts: the history of all of them together is what clients see of a history of the model, no thread panics, also not that of the job, and on every connection that a node opened it has sent the line "up", or the start of it, to `localhost:8081` (`Wandler/Examples/HeraldServer.lean`) | proved |
| **Every execution of several processes of `cmd/shop`**, which use one database and ask a payment provider, each with any number of crashes and restarts. The HTTP history of all of them together and the connections that they opened come from one run of the model of the shop, and no thread panics (`nodes_correct`, `nodes_safe` in `Wandler/Examples/ShopNodes.lean`, from `App.adequacy_service_jobs_database_of`). The processes also go on by themselves with orders that the provider has not answered, and all this holds whichever of these orders they ask about, and whenever. For a shop without sessions and orders at first: nobody is told of an order without a login with the right password, or with a token after its logout; users are shown only the orders of their own tenant, and cannot tell that there are others; who reads the list of the orders page by page misses none that was there before, and sees none twice; an order has one amount, is not both `paid` and `declined`, and once a user is told of it, it is not lost in a crash; the shop says `paid` only if the provider has said so, in the JSON of a whole HTTP response with the status 200 or 201 to the request for this order; and the provider is asked only to charge orders that users have sent, with one HTTP request for each order, the same bytes each time (`Wandler/Examples/ShopGuarantees.lean`). All this also holds while the service is updated one process at a time, when some processes run `cmd/shop` and others its first version `cmd/shopv1`, and whatever address each process listens on, if all ask the same payment provider and let a session last as long (`ShopExecution`) | proved |
| **Every execution of several processes of `cmd/ledger`**, which move money between accounts in one database, each with any number of crashes and restarts, for a database that has the accounts and no transfer at first. The sum of all balances never changes, and no balance is negative. Once a client is told that a transfer is done, every list of the entries of its two accounts that is begun later has it. A listed transfer is one that a client asked for, and no list has one transfer ID twice. The first balance and the entries of a list add up to the balance on its last page, also if transfers happen while a client reads page by page (`Wandler/Examples/LedgerGuarantees.lean`, from `StoredApp.nodes_serve`; the model is `Wandler/Examples/Ledger.lean`). There is no authentication | proved |
| **Every execution of several processes of `cmd/starter`**, which keep a value for each name in one database, each with any number of crashes and restarts, for a database that is empty at first. A value that a client was told is kept is what every later `GET` answers, if it is not a 503, until another `PUT` for the name (`kept_values_are_read` in `Wandler/Examples/StarterGuarantees.lean`) | proved |
| **Every execution of several processes of `cmd/booking`**, which book rooms in one database, each with any number of crashes and restarts, for a database that has no booking at first. If clients are told that they have two bookings of one room which overlap, one of the two was cancelled before the client of the other was told. The bookings on a page of a list do not overlap. A booking that a client is told it has is in every list that is begun later, until it is cancelled, and then in none. Only who sends the secret with which a booking was made cancels it, where two secrets count as the same if they have the same SHA-256. No answer has a secret (`Wandler/Examples/BookingGuarantees.lean`, from `StoredApp.nodes_serve`; the model is `Wandler/Examples/Booking.lean`). That no row of a table is in the way of a booking is a part of what its transaction has read (`StoredApp.wp_List`) | proved |
| **Every execution of several processes of `cmd/booktable`**, which is `cmd/booking` with its data in two tables of `kv/rows`, each process with any number of crashes and restarts, for a database whose two tables are empty at first: the theorems about `cmd/booking`, with the same statements (`Wandler/Examples/BookTableGuarantees.lean`; the model is that of the bookings, `Wandler/Examples/Booking.lean`, and `Wandler/Examples/BookTableStores.lean` says which rows the tables have in a state) | proved |
| With `store.Postgres`, the tables of `cmd/booktable` are SQL tables with columns of `text`, `bigint` and `boolean`. What plain SQL reads of them agrees with what clients were told, while two processes are killed and lose their connections (`cmd/booktable/postgres_test.go`) | tested |
| **Every execution of several processes of `cmd/board`**, a board for browsers on which users write posts, in one database, each with any number of crashes and restarts, for a database that has no user and no post at first. Who reads the HTML of a list finds the page of some posts, and nothing else: what users have written is in it only as text (`posts_are_text`). Each post on a page was sent in a form with the token of a login as its author, and not on a page of another site (`posts_were_asked`). Once a client is told that a post is written, every list that is begun later has it under the name of the user who sent it, unless a request to delete it has arrived that has the token of a login as its author and was not made on a page of another site (`posted_posts_stay`, and `only_authors_delete` for every post that was on a page). If a page of another site makes a browser send a form, also with the cookie of a user, then clients see nothing else than what they could see without this request (`other_sites_change_nothing`, in `Wandler/Examples/BoardGuarantees.lean`, from `StoredApp.nodes_serve`; the model is `Wandler/Examples/Board.lean`, and its pages are in `BoardPages.lean`) | proved |
| The tables of an application with a database, whose rows are a function of the state of its model: what a put and a delete change, and what a page of a table is (`KvStore.Holds` in `Wandler/Kv/Tables.lean`) | proved |
| Rows with typed columns for an application with a database, and indexes of them (`kv/rows`). The rows are keys and values of `kv/`, so the model of the database is as it was. An application says which rows a table has in a state of its model, and `Rows.Table.Holds` in `Wandler/Kv/Rows.lean` says how a database holds them: the table, and for each column with an index and each value the rows that have it. A row is read as it was written, whatever bytes its texts have (`Rows.Table.rowOf_fields` in `Wandler/Kv/RowsFacts.lean`). After `Put` and `Delete` the database holds the new rows and their indexes (`put_puts`, `delete_deletes` in `Wandler/Kv/RowsWrites.lean`), and after `Insert` and `Remove`, which do not read, if there was no row with the key, or the row that was given (`insert_inserts`, `remove_removes` in `Wandler/Kv/RowsKnown.lean`). What a transaction has read is a row of the table, and a page of an index is the page of the rows with the value (`Rows.Table.Holds.found`, `pageBy`). `Put` and `Delete` of a table with more indexes keep the table with fewer, for a new version of a program that adds an index (`Wandler/Kv/RowsIndexes.lean`) | proved |
| The Go functions of package `kv/rows` build these transactions, and return the rows that the bytes are (`Wandler/Proof/Rows.lean`, `Wandler/Proof/RowsKnown.lean`). `Wandler/Kv/RowsKit.lean` and `Wandler/Proof/RowsKit.lean` have what the proofs of an application need beside: the values of a row as the Go code reads them, keys of two parts, a page of an index as a page of the model, and the rules for an application of the kind of `StoredApp` | proved |
| With `store.Postgres`, a table of `kv/rows` is an SQL table with these columns, of the types `text`, `bigint`, `timestamptz` and `boolean`, and each index a second one. What is put into it is read back as the same bytes, also by other processes, while connections are cut and processes are killed (`kv/store/columns_postgres_test.go`, `TestPostgresHistories`) | tested, with `model` |
| From an answer in a history of a model to the state in which its request acted, and the order of these states (`App.Explains`, `App.Run.prefix_follows` in `Wandler/App/Moments.lean`), and what a client has that read a list page by page (`GotPages` in `Wandler/App/Pages.lean`), for theorems about what clients see. Which requests had arrived when an answer left (`App.Explains.before_answer` in `Wandler/App/Before.lean`) | proved |
| What an application with its state in a database needs beside its model, if it answers each request after one action (`StoredApp` in `Wandler/App/Stored.lean`): the rules for its requests that read and that write, its `Mux` from the functions of its routes (`App.serves_of_routes` in `Wandler/App/RouteTable.lean`), and every execution of any number of its processes (`StoredApp.nodes_serve`, `nodes_parts` and `nodes_safe` in `Wandler/App/StoredNodes.lean`) | proved |
| What an application needs beside its model if it has its state in a database and also asks other servers, starts jobs, or depends on its settings (`ServiceApp` in `Wandler/App/Service.lean`): one set of rules for what a request or a job does next, which are a transaction (`wp_BeginView`, `wp_DoOrStop`), a question to another server (`wp_Ask`) and the start of a job (`startJob`, `works_any`), so that an application shows three kinds of things: each route answers as its procedure says (`Answers`), each transaction is a step of the model (`Commits`), and each job does its work (`Works`). Every execution of any number of its processes on the machine of services is one run of its model, for clients and for what the network carried to other servers, and no thread panics (`ServiceApp.nodes_serve` and `nodes_safe` in `Wandler/App/ServiceNodes.lean`). For proofs about such models, where requests and jobs act between the actions of a job: `App.Run.sound_trace` in `Wandler/App/JobsSound.lean` | proved |
| **Every execution of several processes of `cmd/relay`**, which take items from clients, keep them in one database and deliver each to another server in a thread of its own, and try again after some time if that server has not taken it, each with any number of crashes and restarts, for a database that is empty at first and processes whose settings name the same other server. On every connection to another server, an item that a client handed in was sent, or the start of it, to that server, and nothing else (`sends_only_handed_in` in `Wandler/Examples/RelayGuarantees.lean`). What was sent on two connections is explained by two items that have the same value if they have the same name (`one_value_for_a_name`). If a client was told that an item is delivered, it was sent whole, and the other server answered with the status 200 (`delivered_means_taken`). No thread panics, also not those of the deliveries (`safe`). In every database that holds a state of the model, an item that a client would be told is pending has its name in the table that the processes read to try again (`Stores.pending_waits` in `Wandler/Examples/RelayStores.lean`). No theorem says that an item is delivered | proved |
| While the other server is down, `cmd/relay` sends no more than a fixed number of requests at the same time, and waits longer each time before it tries again. When the other server is back, the items that were taken meanwhile are delivered without another request and without a restart, and items that it never takes do not hold back the others (`examples/relay/relay_test.go`, and with two processes on PostgreSQL `cmd/relay/postgres_test.go`) | tested |
| **Every execution of the program `cmd/news`**, which calls `ServeAll`, and whose clients get messages while the response goes on (Server-Sent Events): the history is what clients see of one run of the model, also of the responses that are not complete, and it does not panic. At every moment there is one list of messages, each posted by a request of its own, and whoever reads along has a beginning of the events of this list (`one_board` in `Wandler/Examples/NewsServer.lean`). A client that asks again, after the last message that it got, misses none and gets none twice (`Explains.ask_again` in `Wandler/Examples/News.lean`) | proved |
| **Every execution of the program `cmd/upload`**, which says how many lines and bytes a body has, and reads it while it arrives: each response with the status 200 answers a request that has arrived to its end, and has the right numbers for its whole body (`counted` in `Wandler/Examples/UploadServer.lean`). A client whose upload is cut gets no numbers: what leaves before a request is complete belongs to a 404 or a 405 (`early_refused`). It does not panic. The same for every application that is given by what it may answer to a request (`UploadRules` and `uploads_adequacy` in `Wandler/App/Uploads.lean`) | proved |
| `cmd/upload` does not keep the body: it counts one of 256 MB with less than 32 MB of memory, those of the client included (`cmd/upload/main_test.go`) | tested |
| **Every execution of several processes of `cmd/counts`**, which takes files of up to 1 TiB from clients of HTTP/1.1 and HTTP/2, counts their lines and bytes while they arrive, and keeps the numbers in one database, each process with any number of crashes and restarts, for a database whose table is empty at first. A client that gets a 200 for its file gets the numbers of the whole file. Whoever asks for a name gets the numbers of a whole file that was put there, and not of one that was replaced before the question came. Once a client was told the numbers, nobody who asks later gets a 404. What a client gets before its file has arrived to its end is an error, so nobody gets numbers of a part (`Wandler/Examples/CountsGuarantees.lean`). Clients see one run of the model (`Wandler/Examples/Counts.lean`), which has the files themselves as its state, and no process panics (`nodes_serve`, `nodes_safe` in `Wandler/Examples/CountsServer.lean`) | proved |
| `cmd/counts` counts a file of 1 GB with at most 30 MB of memory, over HTTP/1.1 and over HTTP/2 | measured |
| A server with `ServeAllUploads` needs 1.1 times the CPU time of one with `net/http` to take 1 GB over HTTP/2 from `curl`, in the same time. From a client in Go, which sends faster, it takes 1.6 times as long (`BenchmarkHTTP2Upload` in `h2bench_test.go`) | measured |
| The clock for handlers (`clock/`) never goes back, whatever happens to the computer's date (`wp_Clock_Now` in `Wandler/Proof/Clock.lean`); times in models of applications (`App.withClock`) | proved |
| Tokens that expire: the handlers of a second example (`examples/tickets/`) follow its model, where a ticket works until its lifetime has passed and never after (`Wandler/Examples/Tickets.lean`) | proved |
| Sessions of the shop end with time, whatever the clocks of the nodes show. A session is used only while the clock of the node shows a time before its end, and once a token from a login has got 403, it is of no use at any node. Each answer says what the clock showed, so these theorems are about what clients see. If no clock is more than `skew` seconds wrong, no session is used `lifetime + 2 * skew` seconds after its login (`Wandler/Examples/ShopExpiry.lean`) | proved |
| **Every execution of the program `cmd/tickets`**, whatever the computer's clocks do: the history is what clients see of a history of the model, it does not panic, and once a ticket that it gave out has been refused, that ticket is refused for ever (`Wandler/Examples/TicketsServer.lean`) | proved |

So these programs are verified from `main` to the bytes on the network. The theorems about
executions do not mention Iris. This is one of those about `cmd/docs`, where `Execution` is the
operational semantics of Go, `httpOf` reads the HTTP history off the bytes received and sent, and
`pathSegments` are the decoded segments of the path:

```lean
theorem plan_needs_alice (execution : Execution program history threads machine)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (sent : httpOf Limits.default history = before ++ .resp requestId response :: after)
    (shown : response.body = ascii "The plan is secret.\n") :
    ∃ (loginId : ReqId) (login : Wandler.Request), .req loginId login ∈ before ∧
      login.method = ascii "POST" ∧
      login.pathSegments = some [ascii "login", ascii "alice"] ∧
      login.body = ascii "a-secret"
```

It is about responses that leave completely. `plan_needs_alice_shown` says the same of a response of
which a client has only a part, because the connection was lost: Alice logs in before the first byte
of the document leaves. For `cmd/docsdb` this also covers the responses that a crash cut off
(`content_needs_login_shown`).

Both are about bodies. The model lets the server choose any unused token, so it does not say that a
token tells nothing about the document (`login_may_return_content`).

## Layout

| Path | |
|---|---|
| `wandler.go`, `stream.go`, `upload.go`, `server.go`, `reader.go`, `message.go`, `chunked.go`, `address.go` | the server and the HTTP/1.1 parser |
| `uploadmux.go` | routes for a server that reads bodies while they arrive |
| `log.go` | what `Config.Log` hears of each response |
| `observe/` | functions for it, which write a line for each response and count them for Prometheus, and one that counts what else happens in a program, trusted |
| `health.go` | what a server says to a load balancer that asks whether to send it requests |
| `versions.go`, `h2conn.go`, `h2flush.go`, `pause.go` | the server for clients that speak HTTP/1.1 or HTTP/2, and the connections of HTTP/2 |
| `h2upload.go` | the requests of HTTP/2 whose bodies handlers read while they arrive |
| `h2message.go` | the requests and responses of HTTP/2, as header fields |
| `url.go` | what handlers read of a request: header fields, path, query and forms |
| `mediatype.go` | whether a request says that its body has a given type |
| `mux.go` | a router |
| `lineclient.go` | `AskLine`, which asks another server for a line |
| `httpclient.go`, `httpanswer.go` | `Ask`, with which a handler asks another HTTP server, and the parser of responses |
| `tcp/` | the network, trusted |
| `hpack/` | the compression of header fields for HTTP/2 |
| `h2/` | the frames of HTTP/2 |
| `input/` | what clients write into paths and queries: names, numbers, and which page of a list they ask for |
| `json/` | reading and writing JSON, and helpers for handlers that speak it |
| `settings/` | the settings that a process was started with, from its arguments and its environment, trusted |
| `secret/`, `cmd/password/` | whether a password is right, without the password itself, and the digests of tokens, trusted, and a program that makes the text which is kept instead of a password |
| `account/` | users who register, log in with a password and change it, and their sessions, with a limit on wrong passwords, in the database of `kv/`: [docs/writing-an-app.md](docs/writing-an-app.md#add-a-login) says how an application has them |
| `html/` | pages for a browser, in which what a user has sent stays text: [docs/writing-an-app.md](docs/writing-an-app.md#answer-with-pages) says how an application uses this package and the next two |
| `browser/` | cookies, redirections after a form, and `Guard`, which refuses the forms that a page of another site has sent |
| `static/` | a file that is a part of the program, such as a style sheet, which browsers keep |
| `kv/` | a database of keys and values with transactions, and with views, which only read, trusted. `kv/store` has the interface to a database, and implementations in memory, on PostgreSQL and on `database/sql` |
| `kv/retry/` | transactions that are done again if they fail |
| `kv/rows/` | rows with typed columns in the tables of `kv/`, and indexes of them: [docs/writing-an-app.md](docs/writing-an-app.md#rows-with-columns) says how an application uses them, and [docs/rows.md](docs/rows.md) why they are made so |
| `snapkv/` | the same for a database with snapshot isolation, trusted. `snapkv/store` has the interface to a database, and an implementation in memory |
| `examples/docs/`, `cmd/docs/` | an application where users log in to read and share documents, and a program that serves it |
| `cmd/docstls/` | a program that serves the same application to clients that speak HTTP/1.1 or HTTP/2 inside TLS |
| `examples/docsdb/`, `cmd/docsdb/` | the same application with all its data in the database and the logins of `account/`, and a program that serves it |
| `examples/docssnap/`, `cmd/docssnap/` | the same application on a database with snapshot isolation, and a program that serves it |
| `examples/shop/`, `cmd/shop/` | an application where users of several tenants place orders that another server charges, asked over HTTP or HTTPS and with JSON, and read them page by page, with all its data in the database, and a program that serves it. The model and the proofs are `Wandler/Examples/Shop*.lean`; what users and the payment provider can rely on is in `Wandler/Examples/ShopGuarantees.lean`. `scripts/demo-shop.sh` runs two of these servers on one PostgreSQL, kills one, and updates one, and shows that an order whose server was killed is paid without another request. `scripts/update-shop.sh` replaces them one after the other under load |
| `examples/ledger/`, `cmd/ledger/` | an application that moves money between accounts, whose requests and responses are JSON, with all its data in the database, and a program that serves it. `scripts/demo-ledger.sh` runs two of these servers on one PostgreSQL, kills them again and again while clients move money, and shows that the sum of all balances stays the same. `docs/writing-an-app.md` shows how it was made |
| `examples/starter/`, `cmd/starter/` | the smallest application with its data in a database, which keeps a value for each name. `scripts/new-app.sh NAME` makes a copy of it with its proofs, to begin a new application: see [docs/writing-an-app.md](docs/writing-an-app.md) |
| `examples/relay/`, `cmd/relay/` | an application that takes items, keeps them in the database and delivers each to another server over HTTP, in a thread that no request waits for, again and again until that server has taken it, and a program that serves it. It is written with `ServiceApp`, and `scripts/new-app.sh --service NAME` makes a copy of it with its proofs: see [docs/writing-an-app.md](docs/writing-an-app.md#ask-other-servers-and-work-without-a-request) |
| `kv/serve/` | the main function of programs with their data in a database: flags, the choice of the database, signals and the server. The first three are trusted |
| `examples/booking/`, `cmd/booking/` | an application that books rooms, so that no two bookings of one room overlap, whose requests and responses are JSON, with all its data in the database, and a program that serves it. It was made by following `docs/writing-an-app.md` |
| `examples/booktable/`, `cmd/booktable/` | the same application once more, with its data in two tables of `kv/rows`: tables with columns, and an index. It has the model and the theorems of the bookings. [docs/writing-an-app.md](docs/writing-an-app.md#with-package-kvrows) compares the two |
| `examples/board/`, `cmd/board/` | an application for a browser: a board on which users who log in write posts that everybody can read, with pages and forms and without a script, with all its data in the database, and a program that serves it |
| `cmd/shopv1/` | the first version of `cmd/shop`, kept as an example of an update: both versions may run together |
| `docs/writing-an-app.md` | how to write and prove a new application, step by step |
| `docs/operations.md` | how to run a service so that the assumptions of its theorems hold |
| `docs/trusted.md` | what the theorems trust, and which tests look for errors in it |
| `docs/rows.md` | the design of `kv/rows`: where the rows are in the database, what is proved and trusted, what it costs, and what must hold when the columns or indexes of a table change while servers run |
| `cmd/provider/` | a stand-in for the payment provider of `cmd/shop`, for tests and demonstrations: a server with the HTTP API that `Provider` in `examples/shop/provider.go` describes |
| `internal/shopload/`, `internal/plainshop/` | a program that measures how fast `cmd/shop` answers, and the same shop with `net/http` and pgx, to compare with |
| `cmd/balance/` | sends orders to several servers of `cmd/shop` as a load balancer does, and counts those without a response |
| `cmd/expiry/` | a program that shows a document for an hour |
| `cmd/first/` | a program that tells one request that it is the first, for clients that speak HTTP/1.1 or HTTP/2 |
| `examples/stock/`, `cmd/stock/` | an application that keeps a list of items, whose requests and responses are JSON, and a program that serves it |
| `cmd/gate/` | a program that shows a document to those whom another server approves |
| `cmd/guard/` | the same, where the other server is an HTTP or HTTPS server |
| `cmd/herald/` | a program that says hello, and tells another server when it starts |
| `cmd/news/` | a program where clients that speak HTTP/1.1 or HTTP/2 post messages, and read along in a browser while messages come |
| `cmd/upload/` | a program that says how many lines and bytes a body has, which may be larger than the memory |
| `examples/counts/`, `cmd/counts/` | an application that does this for files with names and keeps the numbers in the database, and a program that serves it: an `UploadMux` with one route that reads the body while it arrives and two that do not |
| `clock/` | the time since a server started, and the computer's date, for handlers, and a function that waits, for threads that do something again and again |
| `examples/tickets/`, `cmd/tickets/` | an application that issues tickets which expire, and a program that serves it; the model and the proofs are `Wandler/Examples/Tickets*.lean` |
| `Wandler/Http/` | what bytes mean: messages, histories, well-formedness. Plain Lean |
| `Wandler/Http/Abnf.lean`, `Rfc3986.lean`, `Rfc9110.lean`, `Rfc9112.lean`, `Supported.lean` | what an HTTP/1.1 message is, rule by rule as in the RFCs, and which messages Wandler does not read |
| `Wandler/Http/Hpack/` | what a compressed block of header fields means in HTTP/2, with a decoder and an encoder. `scripts/hpack_tables.py` takes the tables and the examples from the text of the RFC |
| `Wandler/Http/H2/` | HTTP/2: frames, messages and connections, next to RFC 9113. Plain Lean |
| `Wandler/Json/` | what JSON texts mean, next to RFC 8259, with a reader and a writer. Plain Lean |
| `Wandler/Html/` | what the bytes of a page mean, next to the HTML Standard, with a writer. Plain Lean |
| `Wandler/Net/` | the model of the network, and its Iris specifications |
| `Wandler/Dial/` | the same for the connections that a program opens to other servers, and the rules for applications whose model has calls of other servers |
| `Wandler/Kv/` | the model of the database, its Iris specifications, and the rules for applications that keep their state in it. `Pages.lean`: every range of a table has exactly one page, and pages read one after another are one longer page. `Replay.lean` checks histories of a real database against the model. `Rows.lean` and the files beside it: rows with columns, and their indexes |
| `Wandler/SnapKv/` | the model of the database with snapshot isolation, its Iris specifications, and its operations as actions of `Snapshot.app` |
| `Wandler/Settings/` | the model of the settings of a process, and its Iris specification |
| `Wandler/Service/` | services, which use the database and call other servers on several nodes: the machine, the rule for applications that keep their own state in the database, and what a proof in Iris says of executions |
| `Wandler/Framework/` | `Contract`, the interface between the framework and an application, the framework's invariant, and what clients see of what handlers answer (`Wire.lean`) |
| `Wandler/App/` | models of applications: the definitions and what holds for every model, in plain Lean, their contract, and what a proof in Iris says of executions; models in two layers, and a database with snapshot isolation as the lower one |
| `Wandler/Examples/` | the models of these applications, the proofs that their handlers follow them, and the theorems about the programs; the model of `examples/docs` over a database with snapshot isolation, and write skew |
| `Wandler/Spec/` | the specifications of `Serve`, `ServeAll`, `ServeUploads` and `ServeAllUploads` |
| `Wandler/Proof/` | the proofs about the Go code |
| `Wandler/Code/`, `Wandler/GeneratedProof/` | generated from the Go code; do not edit |

To review the specification, read `Wandler/Http/History.lean`, `Wandler/Net/Impl.lean`,
`Wandler/Framework/Contract.lean`, the definitions of `wire` and `OrderedContract.onWire` in
`Wandler/Framework/Wire.lean`, and `Wandler/Spec/Serve.lean`, in this order. For what a message
is, put RFC 9112 beside `Wandler/Http/Rfc9112.lean` (and RFC 3986 and RFC 9110 beside the files with
their numbers), then read `Wandler/Http/Supported.lean` and the statements of the theorems in
`Wandler/Http/Agree.lean` and `Wandler/Http/Unique.lean`. The parsers in `Wandler/Http/Message.lean`
and their proofs need no review. For the date and the type of a response, read
`Wandler/Http/Date.lean`, `render_date` in `Wandler/Http/DateAgree.lean`, and `Response.onWire`.
For the responses of which a client has
only a part, read the definitions in `Wandler/Http/Stream.lean` and `Wandler/Http/Parts.lean`. For
handlers that send their response in parts, read `StreamContract`, `canFlush` and `isStreamHandler` in
`Wandler/Framework/Contract.lean`, and `Serve.stream_spec` in `Wandler/Spec/Serve.lean`. For both
versions of HTTP, read `Wandler/Http/H2/Stream.lean`, `Wandler/Http/VersionsStream.lean`,
`PartsContract` and `ServeAll.stream_spec`. For such a handler of a model, read `App.Shows` in `Wandler/App/Parts.lean`. For a program with such handlers,
read the first section of `Wandler/Examples/News.lean`, `Explains` there, and the last section of
`Wandler/Examples/NewsServer.lean`. For handlers that read the body while it arrives, read
the definitions in `Wandler/Http/Uploads.lean`, `UploadContract` in `Wandler/Framework/Uploads.lean`,
`Wandler/Spec/Uploads.lean`, `UploadRules` in `Wandler/App/Uploads.lean`, and the last section of
`Wandler/Examples/UploadServer.lean`. For such a handler of a model, read `App.ProducesUploads` in
`Wandler/App/UploadApp.lean`, `Wandler/Examples/Counts.lean` and `Wandler/Examples/CountsGuarantees.lean`.
For both versions of HTTP, read `Wandler/Http/VersionsUploads.lean`, the definitions in
`Wandler/Http/H2/Uploads.lean`, `UploadAllContract` in `Wandler/Framework/UploadsAll.lean`, and
`Wandler/Spec/UploadsAll.lean`.
For applications, read `Wandler/App/Model.lean`, the statement of `ofApp_good` in `Wandler/App/Contract.lean`, and
`Wandler/Examples/Docs.lean`. For what a target or a form means, read `Wandler/Http/Url.lean`, and
for which route gets a request, `Wandler/Http/Routes.lean`. For the program, read `Execution` in
`Wandler/App/Adequacy.lean` and the last section of `Wandler/Examples/DocsServer.lean`. For the
database, read `Wandler/Kv/Impl.lean`, the statements of `wp_kvCommit` in `Wandler/Kv/Specs.lean`
and `App.wp_commitTxn` in `Wandler/Kv/App.lean`, `Stores` in `Wandler/Examples/DocsDbStores.lean`, and the
last section of `Wandler/Examples/DocsDbServer.lean`. For rows with columns, read `Wandler/Kv/Rows.lean` up to
`Table.Deletes`, the definitions in `Wandler/Kv/RowsKnown.lean`, and the statements of `wp_Put` and `wp_ListBy` in
`Wandler/Proof/Rows.lean`. For logins, read `Wandler/Account/Model.lean`, and
`Wandler/Examples/DocsDbModel.lean` for an application that has them. For several servers with one database, read
`DbNodesExecution` in `Wandler/Kv/Nodes.lean` and `Wandler/Examples/DocsDbNodes.lean`. For the
database with snapshot isolation, read
`Snapshot.Step` and the statement of `Snapshot.produces_atomic` in `Wandler/App/Snapshot.lean`,
`Wandler/SnapKv/Impl.lean`, the transactions in `Wandler/Examples/DocsSnap.lean`, and the last
section of `Wandler/Examples/DocsSnapServer.lean`. For the clock, read `Wandler/App/Clock.lean`,
`ClockExecution` in `Wandler/App/ClockAdequacy.lean`, and the last section of
`Wandler/Examples/TicketsServer.lean`. For connections to other servers, read
`Wandler/Dial/History.lean`, `Wandler/Dial/Impl.lean`, and `DialExecution` in
`Wandler/Dial/Adequacy.lean`. For models that call other servers, read the first two sections of
`Wandler/App/Calls.lean`, `App.ProducesWithCalls` in `Wandler/Dial/App.lean`, and
`Wandler/Examples/Gate.lean`. For models
that ask other HTTP servers, read the definitions in `Wandler/Http/Answer.lean` up to `IsAnswer` next to
RFC 9112, the statements of `readAnswer_iff`, `isRequest_asSent` and `parseRequest_asSent` in
`Wandler/Http/AnswerAgree.lean`, `Procedure.askHttp` in `Wandler/App/AskHttp.lean`, the statement of
`wp_Ask` in `Wandler/Proof/HttpClient.lean`, and the last section of
`Wandler/Examples/GuardServer.lean`. For TCP connections that are used more than once, read `DialEvent`
in `Wandler/Dial/History.lean`, `LeavesOpen` in `Wandler/Http/KeepAlive.lean`, and the statement of
`wp_KeepDialed` in `Wandler/Proof/Keep.lean`. For
services, read `Wandler/Settings/Impl.lean`, `Wandler/Secret/Impl.lean`, `ServiceExecutionOf` and
`ServiceExecution` in
`Wandler/Service/Machine.lean`, `CommitsOwn` and the statement of `App.wp_commitOwnTxn` in
`Wandler/Service/Database.lean`, the statement of `App.adequacy_service` in
`Wandler/Service/Adequacy.lean`, and the last section of `Wandler/Examples/GateNodes.lean`.
For a service as a whole, read `Wandler/Examples/Shop.lean`, the first section of
`Wandler/Examples/ShopHistory.lean`, `FitsStored` and `settingsOf` in `Wandler/Examples/ShopStores.lean`,
`ShopExecution` in `Wandler/Examples/ShopNodes.lean`, the first
section of `Wandler/Examples/ShopExpiry.lean`, and `Wandler/Examples/ShopGuarantees.lean`. For
jobs, read `Wandler/App/Jobs.lean` up to `App.withJobs`, `Wandler/Examples/Herald.lean`, the
statements of `App.Run.at_action_by` and `App.Run.asked_by` in `Wandler/App/JobFacts.lean`, and the
last section of `Wandler/Examples/HeraldServer.lean`. For
compressed header fields, read `Wandler/Http/Hpack/Spec.lean` next to RFC 7541, and the statements in
`Wandler/Proof/Hpack.lean`.
For JSON, read `Wandler/Json/Rfc8259.lean` next to RFC 8259 and `Wandler/Json/Rfc3629.lean` next to
section 3 of RFC 3629, then `Wandler/Json/Meaning.lean`, the statements of `Json.parse_eq_some` in
`Wandler/Json/Agree.lean` and of `Json.encode_isText`, `Json.encode_grammar` and `Json.parse_encode` in
`Wandler/Json/EncodeFacts.lean`, and the last section of `Wandler/Examples/StockServer.lean`.

## Writing an application

[docs/writing-an-app.md](docs/writing-an-app.md) says how to write a new application and prove theorems about what
its clients see, step by step, with the ledger (`examples/ledger`, `cmd/ledger`) as the example. It is for Go
developers, and it does not assume that they know Iris.

## Running a service

[docs/operations.md](docs/operations.md) says how to run a service as several processes on one PostgreSQL
behind a proxy, with the shop as the example: a first start, the settings of PostgreSQL, what a failover does
to the theorems, how to replace the processes one at a time, and what to watch. For each assumption of the
theorems it says who has to make it true, and what is lost if it does not hold.

## Limits

The HTTP is a subset of HTTP/1.1, and of HTTP/1.0 without `Connection: keep-alive`: the body of a
request has a `Content-Length` or is chunked, and any other `Transfer-Encoding` and `CONNECT` get a
400. Chunk extensions and trailer fields are checked and dropped: a handler does not see them. For a
request with a URI as its target, such as `GET http://host/path HTTP/1.1`, a handler gets the path as
the target and the host of the URI as the field `host`, whatever the client sent in `Host`. A URI with
another scheme than `http` and `https`, with user information or without a host gets a 400. So does such a
request in HTTP/2, where the scheme and the host are `:scheme` and `:authority`.
`Supported` in `Wandler/Http/Supported.lean` lists every valid request that is refused. A handler
can send its response in parts with `Flush` to a client that speaks HTTP/1.1 or HTTP/2. Over HTTP/1.0
the response is sent when the handler returns.
`Content-Length`, `Transfer-Encoding`, `Connection` and `Date` are the server's to write. A
handler cannot add `Keep-Alive`, `Proxy-Connection`, `TE` or `Upgrade` either, which HTTP/2 does not
allow in a response: so there is no change to another protocol, and no complete 426. The names of the
fields that a handler adds are kept and sent in lower case. A `Mux` answers 405 to a `HEAD` request
where there is only a route for `GET`.

The third argument of `Serve` is a `wandler.Config` (`config.go`), in which a program may choose
limits. `wandler.Config{}` has the defaults: a head of at most 64 KiB, a body of at most 1 MiB, and at
most 1 MiB of a chunked body that is not its data. A longer head is answered with 431, a longer body
with 413, and bytes that are not a request with 400, and then the connection is closed. A handler does
not see them. Which bytes are a request that is served depends on these three limits, so they are an
argument of `httpOf` (`Limits` in `Wandler/Http/Message.lean`), and the theorems about a program name
its limits.

The server calls the function `Log` of the `Config`, if there is one, for each response when nothing
more of it is sent: with the method, the path, the version, the status, how many bytes of the body
were sent, how long it took, whether the server refused the request, and whether the client did not
get the whole response (`LogEntry` in `log.go`). It is called for both versions of HTTP, and also if a
handler called `Flush` or panicked. It hears nothing where there is no response: of a connection that
ends before a request has arrived, or that the server of HTTP/2 ends because of an error. What it gets
has nothing that is there to be secret: no header fields, no bodies, and of the target only what is
before the first `?`, as queries often carry tokens. It does not get the address of the client either.
What clients put into a path is in it, so an application should not put secrets there.
`observe.Count` and `observe.Print` are such functions, and `observe.Serve` shows the counters to
Prometheus, on a port of its own (`cmd/docs`, `cmd/shop`). A handler can count what else happens with
`observe.Event`: the shop counts the transactions that it tries again and those that are refused, its
questions to the payment provider and those without an answer, and the orders that wait.
[docs/operations.md](docs/operations.md#what-to-watch) says what to look for.

The server waits until `Log` returns. Over HTTP/2, the responses to the other requests of the connection
leave meanwhile.

The specifications of `Serve` and `ServeAll` have one assumption about this function: that it returns
if it is called, whatever it gets, and that what the caller knows still holds then (`isLog` in
`Wandler/Spec/Serve.lean`). It is for the proof of the program to show this, and it is immediate for a
program without the function (`isLog_nil`). The theorems about the executions of a program do not
mention it: those of `cmd/docs` and `cmd/shop`, which have such functions, are the same as before. Nothing
is proved about what the function gets. A call and the two readings of the clock take about 50 ns, and
without the function no clock is read.

A client of HTTP/1.1 that sends `Expect: 100-continue` may wait before it sends the body. The server
tells it to go on, with `100 Continue`, when it has read the head and the body has not arrived. This
is not the answer to the request, so it is no event of `httpOf`; at any other place it is bytes that
the server may not send. That the server does send it is tested, not proved. Any other expectation is
ignored. With `Serve` and `ServeAll`, a handler cannot answer before the body has arrived.

With `ServeUploads` it can, and it reads the body itself (`Upload.Read`). If it answers before all of
the body has arrived, the server closes the connection after the response. If the rest of the body does
not come, `Upload.Read` returns false, and nothing of what the handler has written is sent. The server reads
from the connection only when the handler asks for more, 64 KiB at most, so a slow handler slows the client
down. `Config.MaxBody` limits the length of a body here too, and not the memory, so a program that does not
keep the bodies may set a large one. `Config.RequestSeconds` is for the head of a request, and then for
each part that the handler waits for. `ServeUploads` is for clients that speak HTTP/1.1.

`ServeAllUploads` is the same for clients that speak HTTP/1.1 or HTTP/2. Over HTTP/2 the server calls the
handler on a goroutine of its own when the head of a request has arrived. The client can send 65,535 octets of a
body before the handler has read any of it, and then as much again as the handler has read: a handler that does
not read makes no other request of the connection wait, and the server keeps at most that much of each body. When
the handler has read 32,768 octets, the request is a large one, and the client can send `Config.MaxWindow` octets
before the handler reads more, 1 MiB by default. At most `Config.MaxLarge` requests of a connection are large at
the same time, until their handlers have returned, and the others go on with 65,535 octets. So with the defaults
a connection keeps at most 4 bodies of 1 MiB and 96 of 64 KiB, about 10 MiB. If
the handler answers before all of the body has arrived, the server sends the response, tells the client not to
send the rest (`RST_STREAM` with `NO_ERROR`), and the connection goes on. If `Upload.Read` has returned false,
nothing of what the handler has written is sent or given to `Config.Log`. A request that `Config.MaxBody` does
not allow by its `Content-Length` gets no response over HTTP/2, but the server resets its stream; if it turns out
later that the body is too long, the response is a 413.

A client sends at most one window for each round trip. With 1 MiB and a round trip of 10 ms, that is about 100 MB
per second for a request. A larger `Config.MaxWindow` is faster for clients that are far away, and lets
`MaxLarge` handlers that do not read make the server keep as much more. The window of the whole connection has
1 GiB. It limits nothing: the server reads what arrives at once, whatever the handlers do, and lets the client
send as much again. What the server keeps, the windows of the requests limit.

An `UploadMux` (`uploadmux.go`) is a `Mux` for `ServeUploads`. A program says for each route whether its
function reads the body while it arrives (`HandleUpload`) or gets the complete request, as with a `Mux`
(`Handle`). The functions of the second kind have a limit for the body of their own, the argument of
`NewUploadMux`: a longer one gets a 413, and the function is not called.

`ServeAll` serves clients that speak HTTP/2 too, if they start with its preface: there is no change
from HTTP/1.1 to HTTP/2 on a connection. Inside TLS (below) a client learns from the handshake that it
may do so. The server calls the handler for each request of
such a connection on a goroutine of its own, and goes on reading the connection while handlers run: a
handler that takes long does not keep the other requests of its connection waiting. So a handler is
called for several requests at the same time, also for those of one client, as with `net/http`. A
client may have 100 requests open at a time, and a request that it has reset counts until its handler
has returned. Of the body of each request, it can send 65535 bytes, and more only of
`Config.MaxLarge` of them at the same time, four by default: the first of which the server has read
32768 bytes, which are then the large ones until their handlers have returned. Of these it can send
`Config.MaxWindow` bytes before the server has read any of them. So a connection keeps
at most 65535 bytes of each body, and `MaxLarge` bodies of the size of the limit. A client that sends
more large bodies at a time than that sends the rest of the others later, and each of those waits for
the handler of one before. A request whose body has at most 65535 bytes keeps nobody waiting once it
has arrived, however long its handler takes. A client that holds back the oldest request that it may
send more of, and waits for the response to a later one first, can wait in vain, until the limit of
time below ends the connection. That the server keeps to this is tested, not proved.

The goroutines of a connection of HTTP/2 share it under a lock. The one that reads waits for data
without the lock (`tcp.Wait`), and takes the data with it (`tcp.Read`), so that all that happens on the
connection happens in the order in which the lock is taken. Only this goroutine refuses a stream or
ends the connection, and never a stream whose request a handler has got: a client that sends a refused
request again does not have it handled twice. The history does not say which streams were refused, so
no theorem about a program says this; it is proved of the server's code against the rules of the
connection (`Progress.handling`).

A response has the type `text/plain; charset=utf-8` if the handler adds no `Content-Type`, and is
not a 204 or a 304: the server does not guess the type from the body. A handler that writes HTML has
to say so. In answer to a `HEAD` request, the server counts what the handler writes for
`Content-Length`, and does not send it. If the handler writes nothing, there is no `Content-Length`.
`Date` is the time that the computer's clock shows. Nothing is proved or assumed about
whether that is right (`unixTime` in `date.go` returns any number in the model), and the histories
of the theorems do not have the date. A clock that shows a time before 1970 or after 9999 gives no
`Date`.

`json.Parse` refuses three kinds of text that RFC 8259 allows: an object that has a name twice, a
string with half of a surrogate pair, and arrays and objects that are nested more than 128 deep.
Programs differ in what they make of the first two. `Wandler/Json/Meaning.lean` has the reasons, and
the other choices. A number stays as it is written, and only `AsInt` reads one, if it is an integer of
64 bits without a fraction or an exponent: there is no conversion to `float64`. There is also none
between JSON and Go structs. The value of a text can take 40 times as much memory as the text, and
reading it 90 times in all, so a server with little memory needs a smaller limit for bodies than the
default.

The server disconnects a client that sends nothing for a minute, or takes no data of a response for
a minute, or has not sent a whole request five minutes after it connected or after the response
before. On a connection of HTTP/2, the five minutes are for the oldest request that the client may
send more of, from when it is that one. There is no such limit while no request arrives, so a client that sends
a ping each minute keeps its connection. While a client waits for a handler, and no request arrives or
handlers have as many large ones as there may be, it may also send nothing, for as long as the
handler takes. But if a
handler waits in `Flush` over HTTP/2, and the client lets nothing of that response leave for more than a
minute, the server resets the stream and `Flush` returns false: a client that sends only pings cannot
keep the handler. The server serves 1000
connections at once, and other clients wait until one of them ends, so 1000 clients that send
nothing can keep others waiting for a minute. The five minutes and the 1000 connections are
defaults, and a `Config` may have others. The limits of a minute are constants
(`tcp/internal/limit/`).

When the server closes a connection after a response, it first ends only what it sends, and drops what
the client still sends, for at most half a second. Otherwise TCP may reset the connection, and a
client that is still sending loses the end of the response. Such a connection counts as one of the
1000. A client that goes on for longer may still lose it.

All theorems are about safety: a server that never answers satisfies them. So they hold whatever these
limits are, and none says that the server keeps them, or that the client gets the response; tests do.

To stop a server, call `tcp.CloseListener`. `Serve` then closes the connections that wait for a
request, answers the requests that have begun to arrive, and returns. The limits above hold for the
clients that it waits for. On a connection of HTTP/2, `ServeAll` refuses requests that begin after
that, and the others have five minutes together to arrive. It waits for the handlers that run, sends
their responses, and then ends the connection with a GOAWAY frame, also when a client has taken too
long, so that the client knows which requests it can send again. Handlers have no limit. The theorems do not say which connections it closes, or that it returns; tests do.

`tcp.ListenTLS(address, certificateFile, keyFile)` is `tcp.Listen` for clients that speak TLS 1.2 or
1.3 (`tcp/tls.go`). In the handshake the client chooses `h2` or `http/1.1` (ALPN), and `ServeAll`
speaks both; `Serve` speaks HTTP/1.1 only, so it is not for such a listener. When the two files change,
new connections get the new certificate; while they do not fit together, the one before stays. In the
model it is `tcp.Listen`: the history of a connection is the data inside TLS, and the theorems are
about that. They do not say that nobody else reads or changes the data, or whom the certificate names.
Client certificates are not supported.

TLS may also end in a proxy in front of the server. Then the theorems are about the bytes between the
proxy and the server, and `Request.RemoteAddr` is the address of the proxy. The address of the client
is only in a field that the proxy adds, such as `X-Forwarded-For` or `Forwarded`. Any client can send
these fields too. So a handler may believe them only if `RemoteAddr` is a proxy that the operator
named, and of several addresses in `X-Forwarded-For` only the last, which that proxy added. Wandler
does not do this for a handler.

A handler can connect to other servers with `tcp.Dial` (`tcp/dial.go`), and then has other functions to
send and receive than the server has for its clients. Each call waits for at most a minute. The
history of these connections has the address that the program asked for and the bytes that it gave to
the network. It does not say who was there, or whether the bytes arrived. `tcp.DialTLS` is the same
for servers that speak TLS, which nearly all public ones do, and has the same model. It fails if the
server has no valid certificate for the host of the address from an authority that the system trusts;
the environment variable `SSL_CERT_FILE` names a file with other authorities (`crypto/x509`). A model
says what is sent to other servers if it is written with `App.withCalls`, where a call is one message
and one answer on a connection of its own.

A connection in the history is one use of a TCP connection, for one message and its answer.
`tcp.KeepDialed` ends it and keeps the TCP connection, which `tcp.DialKept` uses again, as another
connection of the history. The history does not say that they were the same one. If a program calls
`tcp.KeepDialed` though the other server has sent more than was read, or is going to, the next connection
may begin with that, and nothing in the history shows it. So the rule for `tcp.KeepDialed` has a condition
that only a whole HTTP response meets. At most 64 TCP connections to one address wait to be used again,
and 256 in all, each for 30 seconds at most.

`Ask` (`httpclient.go`) is for other servers that speak HTTP. It sends one request and returns the
response, with any status: it follows no redirects. It uses a TCP connection again if the other server
has answered with HTTP/1.1, said where the response ends and sent nothing after it, and if it has no
field `Connection`, or only ones with the value `keep-alive`. A server may close such a connection at
the moment when the next request is on its way. If nothing came back then, `Ask` sends the request a
second time, on a new connection, if the method is GET, HEAD, OPTIONS, TRACE, PUT or DELETE. With any
other method it returns false, and the program has to decide whether to ask again. If the field `TLS`
of its `AskConfig` is set, the connection is one of `tcp.DialTLS`, so for `https` URLs. The model is
the same for both, so no theorem says that something is sent inside TLS only. It speaks HTTP/1.1 only,
and reads responses of HTTP/1.1 and HTTP/1.0. It drops interim responses, such as 103, and chunk
extensions, trailer fields, and the fields `Content-Length`, `Transfer-Encoding`, `Connection` and
`Date`. A `CONNECT` request, a field that a handler may not add to a response, and a line break in a
field are refused before anything is sent. An `AskConfig` also has limits: the seconds from when the
connection is open to the end of the response, by default 60 (if a request is sent a second time, it
has as long again), and the lengths of the head, of the body, and of what a chunked body has besides
its data, with the same defaults as for requests. If a response is longer, late, cut off or not valid,
`Ask` returns false. A server that answers before it has read the whole request, and then closes the
connection, can be one of these cases. A model may always go on without a response, so the theorems
hold whatever the limits are, and none says that the program gets a response, or that it keeps the
limits; tests do. The theorems say that a response was in the bytes that came back. If nothing but the
end of the connection ends the body, they do not say that the other server ended it on purpose:
`tcp.EndedDialed` finds that out, inside TLS too, and the history does not have it. A model cannot tell
either whether the other server has got a request that has no response.

Requests for different clients can follow each other on one TCP connection, as in most HTTP clients. So
`Ask` is not for a server that takes a whole connection for logged in after one request on it, as some do
with NTLM or Kerberos (RFC 4559). HTTP forbids that, unless the connection is secured and for one client
only (RFC 9110, 3.3).

The theorems are about handlers that are proved to follow a contract, which includes that they do not
panic. When another handler panics, the server logs it, answers 500 and closes the connection, unless
it is a connection of HTTP/2, which goes on. Other connections go on. A panic in a goroutine that a handler starts ends the program, as with
`net/http`.

`cmd/docs`, `cmd/docsdb` and `cmd/docssnap` end on SIGTERM: they close the listener, answer the
requests that have begun to arrive, and return from `main`. The theorems cover this, as the signal may
come at any time in the model. They are about safety, so that every such request is answered is tested
(`cmd/stop_test.go`) and not proved.

A connection that a client opens at the moment when the listener closes may still end without a
response. `cmd/shop` avoids this behind a load balancer. On SIGTERM it first answers 503 to
`GET /healthz` for the time of its setting `drain`, and serves all else. The load balancer sends it no
more requests, and then the listener closes. In the model, `GET /healthz` is an action that changes
nothing and may have either answer at any time, so no theorem says when it is 503. Measured with
`scripts/update-shop.sh`: 24 replacements of a server with `-drain=500ms`, under load, lost none of
78671 requests, and 6 replacements without it lost 295 of 14790.

A handler sees the address of the client in `Request.RemoteAddr`. The model says nothing about it: the
theorems hold whatever the addresses are, and none is about them.

Times are those of the server's clock (`clock/`). One theorem relates them to real time, for sessions
of `cmd/shop`, and says what it assumes of the clocks (`no_order_after_lifetime`). The
model of the operating system's monotonic clock says that it never goes back while the program runs,
not that it advances. Linux's stops while the computer sleeps, so what expires then lives longer.

[docs/trusted.md](docs/trusted.md) has a table of all that is trusted, with the tests that look for errors in
it. The theorems also have hypotheses about the meaning of Go, such as `[go.Semantics]`. No proof shows that these do
not contradict each other, and `Tools/Audit.lean`, which looks at axioms, does not see them. `Tools/Overlap.lean`
looks for the simplest contradictions in the rules that goose generates. The model of Go
is for linux/amd64. Programs with the database in memory, which is what they have without `-driver`,
lose it when they end, so the theorems about crashes and about several nodes are not about them.

Trusted: Lean, goose and Perennial's model of Go, the Go toolchain, that the Go code in `tcp/` does
nothing that `Wandler/Net/Impl.lean` does not allow, where what `tcp.Wait` has read ahead counts as
received when `tcp.Read` returns it (in the model `tcp.Wait` does nothing), what `tcp.ReadFull` waits for
counts as received when it returns all of it (in the model it is `tcp.Read`), and `tcp.WriteParts` of three
strings is `tcp.Write` of the three joined, and the models of
`random`, `waitForSignal` and `fail` in `cmd/docs/main.go` and `cmd/docstls/main.go`, of
`waitAnHour` and `fail` in `cmd/expiry/main.go`, of `fail` in `cmd/first/main.go` and
`cmd/stock/main.go`, of `waitAWhile` and `fail` in `cmd/news/main.go`, and of `fail` in `cmd/upload/main.go`. That tokens are hard to guess
is not in the model.
For a program that uses `observe`, also that its functions do nothing that the program or its clients
see: in the model they only return (`Wandler/TrustedCode/github_com/iasakura/wandler/observe.lean`).
In fact they write to standard error, and `observe.Serve` opens another port and answers on it with
Go's `net/http`; these connections are in no history. The function `ticks` in `log.go`, which reads
the clock for `Config.Log`, returns any number in the model, so a proof about a server needs no model
of the clock for it. The function `pause` in `pause.go`, which waits 10 seconds so that `Flush` over
HTTP/2 can give up, returns at any time in the model, so no theorem says how long `Flush` waits.
`logPanic` in `wandler.go` is not translated either, but nothing is trusted about it: the proofs
show that a handler that follows a contract never leads to a call.

For a program that connects to other servers, also: that `tcp/dial.go` does nothing that
`Wandler/Dial/Impl.lean` does not allow, and for `cmd/gate` and `cmd/guard` the models of `fail` in
their `main.go`. Three functions of `tcp/dial.go` have a model that says nothing about the network:
`LimitDialed` does nothing, and `EndedDialed` and `LostDialed` return any Boolean
(`Wandler/TrustedCode/github_com/iasakura/wandler/tcp.lean`). The model does not say either that TCP
connections are used again (`DialEvent` in `Wandler/Dial/History.lean`). That `tcp.DialKept` gives out only
those that are connected to the same address, inside TLS or not as asked, and have nothing on them that
was not read, is trusted, and tested.

A server may work without a request, in threads that it starts: a job, in a model written with
`App.withJobs`. A job may call other servers, and take a transaction of the database as one of its
actions, as a request does (`App.wp_commitTxnAs` in `Wandler/Service/JobsDatabase.lean`). The jobs of
`cmd/shop` do both.
A job of a node that crashes takes no more actions, and the node that starts again starts its jobs
again, so what a job does may be done more than once. For `cmd/herald`, the model of `fail` in its
`main.go` is trusted.

For a program that reads its settings, also: that `settings/` does nothing that
`Wandler/Settings/Impl.lean` does not allow, which is that `Get` returns the same string for a name
every time. What the settings of a process are is not in the model: a theorem holds for the processes
whose settings are as it says.

For a program that checks passwords or compares digests with `secret/`, as `cmd/shop`, `cmd/shopv1`, `cmd/booking`, `cmd/booktable`, `cmd/board` and `cmd/docsdb` do, also:
that `secret/` does nothing that `Wandler/Secret/Impl.lean` does not allow, which is that `Fits` returns the same
answer for the same two strings every time, `Digest` the same digest for the same token, `Hash` a text that the
password fits, and `NewToken` 26 letters and digits. That `Fits` returns
true for the right password only is in no theorem, nor that two tokens have two digests, nor that nobody guesses a
token. `Fits` and `Digest` are not computed in Lean, and they are no axioms: they are declared with `opaque`, so a theorem holds
whatever they are. `examples/docs/` and `examples/docssnap/` keep passwords and tokens as they are.

For a program that uses TLS, with `tcp.ListenTLS` or `tcp.DialTLS`, also: that Go's `crypto/tls` gives
the program the data that the other side sent, and what the model does not say, that nobody else can
read it, and that the other side is the one that its certificate names.

For a program that uses the clock, also: Perennial's models of the computer's clocks and of the
reflection that Go's package `time` uses, and for `cmd/tickets` the models of `random` and `fail` in
its `main.go`. `cmd/docsdb` and `cmd/board` use the clock for the end of their sessions, and `cmd/board` for the times
of its posts. `cmd/relay` uses it only to wait (`clock.Sleep`, which is `time.Sleep`, and may return at any time in
Perennial's model).

For a program that uses the database, also: that `kv/` and the database behind it do nothing that
`Wandler/Kv/Impl.lean` does not allow, and for `cmd/shop` and `cmd/shopv1` the models of
`random`, `waitForSignal`, `fail`, `halt`, `connect` and `waitForBalancers` in their `main.go`, and for `cmd/shop`
that of `pause`. For `cmd/ledger`, `cmd/board`, `cmd/booking`, `cmd/booktable`, `cmd/docsdb`, `cmd/relay`
and `cmd/starter` they are in `kv/serve/serve.go`: `configure`, which reads the flags and returns any string in the
model, `waitForSignal`, `waitForBalancers`, `Fail` and `halt`. `cmd/counts` has the same five in its `main.go`, and `cmd/board` has
`styleSheet`, which returns some string, the same each time: the file that `go:embed` has put into the program. All
ten programs built with the tag `pgx` also have the driver
[pgx](https://github.com/jackc/pgx) for PostgreSQL, which is trusted as the database is; without the
tag, nothing here needs another module. The model of `kv/` asks the database to be strict serializable
and to keep what it has committed. The model has no crash of the database, no other program that writes
to it, and no weaker isolation.

There are two ways to get that from a real database, and what is trusted differs:

* `store.SQL` (`kv/store/sql.go`, used with `-driver`, and with `-numbered` on PostgreSQL) trusts that the
  database's isolation level `SERIALIZABLE` is strict serializable. The file says which settings of which
  databases are. On PostgreSQL, transactions on different keys can make each other fail.
* `store.Postgres` (`kv/store/postgres.go`, used with `-postgres`) does not use that level. It trusts
  PostgreSQL's advisory locks, that each statement at `READ COMMITTED` sees what was committed before it
  started, that a commit is visible before its locks are free, and the argument in the file that
  strict serializability follows. Every program that changes the table must take the same locks. With
  `kv.GetForUpdate` a transaction takes the lock of a key when it reads it, so that others who change the same
  key wait instead of fail (`kv/store/holding.go`). The model has no locks: for proofs it is `kv.Get`.
  A transaction that has listed a table (`kv.List`) and writes takes a lock of the whole table at its commit,
  which the transactions that write to the table share. One that only reads takes no lock. Reads of several
  requests that wait at the same time are sent as one statement (`kv/store/together.go`). That trusts that a
  statement has one snapshot, and that the code gives each request its own part of the answer.

For a program that uses `kv/rows`, also: the function `declare` of that package, which tells `kv/store` the columns of
a table and does nothing in the model, and `kv/store/columns.go`, by which `store.Postgres` keeps such a table in SQL
tables with these columns. What is trusted of it is that the database of `kv/` is the same with it: a value that was
put is the value that is read. `store.Postgres` carries out a put to such a table only if the value is a row of the
table as SQL will write it again, and otherwise the transaction does not commit, which the model allows at any time. So
with `store.Postgres` a text is UTF-8 without a zero byte, an int at most 2^63 − 1, a time at most the last second of
the year 9999, and a bool 0 or 1. That the indexes of a table agree with it is proved, not trusted. Other programs may
read these SQL tables, and must not write to them or change their columns while a server runs.

The model has views, which are transactions that only read (`kv.BeginView`, `KvViewStep` in
`Wandler/Kv/Impl.lean`). `store.Postgres` trusts that a transaction of PostgreSQL at `REPEATABLE READ`
reads from one snapshot, taken at its first statement, and that it has what has become visible by then.
`store.SQL` on PostgreSQL trusts that a `SERIALIZABLE, READ ONLY, DEFERRABLE` transaction has a snapshot that
is a state of the order of the others. `kv/store/view_sql.go` says what it trusts of SQLite. On MySQL and
MariaDB a view always fails. A view has a connection to the database until it ends.

`store.SQL` and `store.Postgres` must not use one table at the same time. Each connection to PostgreSQL holds a lock that names its kind,
and a server does not start while another one uses the table in the other way (`kv/store/kinds.go`, which says
what that asks for). To change from one to the other, stop all servers of the table first.

Neither is proved. `TestPostgresHistories` in `kv/store` looks for errors in both: several processes use one
PostgreSQL at random, while connections are cut and processes are killed, and the model has to
explain every answer. `Replay.isExplanation_explained` (`Wandler/Kv/ReplayFacts.lean`) proves that the
program which decides this accepts only histories of the model. The test can find errors, not
show that there are none.

A crash of the server is in the models: the history and the database stay, the connections are
gone, and a transaction that was being committed may still be committed later. The theorems
about crashes are for a server that keeps the state of its model in the database of `kv/`. For one
that keeps it in memory, as `cmd/docs`, the model would have to go back to its start. For the
database of `snapkv/` they are not proved.

Several servers that use one database are in the models too: each has its own memory and its own
connections, and they share the database and the order in which things happen. The theorems ask
what those about crashes ask, that the state of the model is in the database of `kv/`, and the
database must then be strict serializable across the connections of all the servers. Two
processes of `cmd/docsdb` without `-driver` are not this: each has its own database in memory.
What sends the clients to the servers is not in the model. A load balancer that sends a request
again to another server, when the first did not answer, sends another request: the model may act
on both.

A service uses the database and calls other servers, on several nodes (`Wandler/Service/`). Its
machine is made of the models above, of the network, of `kv/`, of `tcp/dial.go`, of `settings/`, of
`secret/` and of the clocks, and nothing else is trusted for it. A node runs one program with one table of settings,
also after a crash. A process that is started again with another program or with other settings is
another node in the model, and the node that it was takes no more steps: a crash keeps nothing of a
node but its settings and the names of its runs, so the other nodes, the database and the records
cannot tell the two apart. The theorem for nodes with different programs asks that each program is
proved for the same model, with its state in the database in the same way. A new version with another
model, or with other tables, is not covered. When a node crashes while it calls another server, the call stays
without an answer in the model, and its request without a response. The other server may have got
the message: the model says so of every call. The node that starts again knows nothing of the call,
so an application that must not lose it writes to the database before it calls.

The theorems about `cmd/shop` do not say that a request is answered, that the payment provider charges
an order once, or that tokens are hard to guess. They say that the provider gets the same bytes for the
same order, so that it can tell that it has had it before. Nor do they say that an order that waits for
the provider is settled at some time. Each such order is in the table `unsettled`, which every process
reads again and again. A list of orders gets 503 if the database fails while it is read, or if it is MySQL or MariaDB.
The theorems are about a database that has no
sessions and no orders when the first node starts; `nodes_correct` is about any database that holds a
state of the model. The theorems about a mix of versions are for versions that use the same code of the
libraries and the same tables, and that are proved for the same model.

The theorems about `cmd/ledger` do not say that a request is answered, and it has no authentication: whoever can
send it requests can move all the money. They are about a database in which the accounts were just opened
(`Ledger.Opens`), and nothing in the program opens an account. An account has at most 10^16 entries: a transfer
from or to one that has them gets 503.

Nor do the theorems about `cmd/booking` say that a request is answered. It has no users: whoever can send it requests can
book, and can read the names of all bookings. They are about a database that has no booking at first (`Rooms.Opens`). Who
has the secret of a booking can cancel it, and the theorems do not say that nobody finds a text with the same SHA-256. The
database has only this digest, without a salt: a secret must be made at random, and one that a person has thought of
can be found from it. That `secret.Digest` is a function of its argument is trusted, as for the shop. All this is so for
`cmd/booktable` too, where the database that has no booking is `BookTable.Opens`. On PostgreSQL it answers 503 to a
booking whose name has a zero byte, each time, as a column of text cannot have one.

The theorems about `cmd/board` do not say that a request is answered. They are about a database that has no user and no post at
first (`Board.Opens`). Who has the token of a user can write and delete as this user. The server speaks HTTP, so it belongs
behind a proxy that speaks HTTPS, and the cookie is then better for HTTPS only (`isSecure` in `cmd/board/main.go`). That a form of
another site is found out is proved for browsers that do what `Request.IsFromPage` says. Nothing limits how many posts a user writes.
That too many wrong passwords for a name get a 429 is tested (package `account`), and no theorem says it.

The theorems about `cmd/counts` do not say that a request is answered, and it has no authentication. That it does not keep
the files is measured, and no theorem speaks of memory. An `UploadMux` reads bodies of the routes that do not read
them while they arrive, up to the limit of `NewUploadMux`, which is 1024 bytes here.

For a program that uses the database with snapshot isolation, instead: that `snapkv/` and the
database behind it do nothing that `Wandler/SnapKv/Impl.lean` does not allow, and for
`cmd/docssnap` the models of `random`, `waitForSignal`, `fail`, `halt` and `connect` in its
`main.go`. The model of
`snapkv/` asks the database to take the snapshot of a transaction when it begins, with every commit
that was made before, and to refuse a commit when a transaction that committed since has written one
of the same keys. `snapkv/store` has only a database in memory: one on `database/sql` is not written.

When the database fails, or refuses a transaction because another one has changed what it has read,
`cmd/board`, `cmd/booking`, `cmd/booktable`, `cmd/counts`, `cmd/docsdb`, `cmd/docssnap`, `cmd/ledger`, `cmd/relay`, `cmd/shop` and `cmd/starter` do the transaction up to
four times. If each try fails, `cmd/docssnap` answers 403, and the others 503, and a delivery of `cmd/relay` ends, and is tried again later. A list of orders or of posts, which others cannot make fail, is
read once. No theorem says how often that
is. All ten stop when the database cannot say whether it committed a transaction: the models have no
response for a request whose action may or may not have happened.

## Building

```sh
lake build                    # check the proofs; the first time also builds part of Perennial
scripts/translate.sh          # after changing Go code: regenerate the Lean translation
lake build model              # the Lean definitions as a program, for the Go tests
WANDLER_MODEL=$PWD/.lake/build/bin/model go test .
go test -run '^$' -bench . .   # benchmarks, with net/http for comparison
scripts/h2spec.sh             # the cases of h2spec; it downloads h2spec on Linux
```

[perennial]: https://github.com/mit-pdos/perennial
