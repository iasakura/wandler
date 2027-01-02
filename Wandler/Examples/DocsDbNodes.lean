/-
Several processes of the program `cmd/docsdb/main.go` that use one database.

The theorems of `Wandler/Examples/DocsDbServer.lean` are about one process. These are about any
number of them, the nodes, which all use one database, and each of which may crash and start again
at any time (`DbNodesExecution`, Wandler/Kv/Nodes.lean). They do not mention Iris, and hold
whatever the database `store` holds when the nodes first start. The history is that of all the
nodes and all their runs together, in the order in which things happened:

* `nodes_correct`: the HTTP history is well-formed and in the order of HTTP/1.1, and it is one that
  the model produces. The model is that of one server: a client cannot tell several nodes from one.
* `nodes_safe`: no thread of any node panics or gets stuck.
* `nodes_content_needs_login`: a response that shows the content of a document leaves only after
  a request with the password of one of its readers arrived, at the same node or at another.
* `nodes_logout_works` and `nodes_logout_all_works`: after a logout at one node, a GET request with the
  token does not succeed at any node.
* `nodes_change_works`: after a change of the password at one node, a login with the one from before does not succeed at
  any node, unless it fits the same text as a later one.

The proof about the program is the one for one process (`runs`): it uses only what all nodes share.
-/
module

public import Wandler.Kv.Nodes
public import Wandler.Examples.DocsDbServer

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.docsdb

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExts_hasSecret dbExts_hasClock dbExts_hasReflect dbExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {store : KvStore} {history : List NetEvent} {system : DistCfg}

theorem nodes_adequate (execution : DbNodesExecution program store history system) :
    (Wf (httpOf Limits.default history) ∧
      (docsApp store).ProducesOnWire (httpOf Limits.default history)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  ⟨StoredApp.nodes_serve (runs store) (DocsDb.stores_stateOf store) execution,
    fun _ _ _ => StoredApp.nodes_safe (runs store) (DocsDb.stores_stateOf store) execution⟩

/-- `nodes_adequate`, for the parts of responses. Whatever a client has of a response, also of one
that the crash of a node or a lost connection cut off, is the beginning of a response that the
model could have given when the last of it left. -/
theorem nodes_parts (execution : DbNodesExecution program store history system) :
    PartsFit (docsApp store).ProducesOnWire (streamOf Limits.default history) :=
  StoredApp.nodes_parts (runs store) (DocsDb.stores_stateOf store) execution

/-- What clients see of all the nodes together is what the framework promises to every application
(`Wf`), the order of HTTP/1.1 (`InOrder`) and what the model allows (`App.ProducesOnWire`), for
the passwords, documents, readers and sessions that the database holds when the nodes first
start. -/
theorem nodes_correct (execution : DbNodesExecution program store history system) :
    Wf (httpOf Limits.default history) ∧ InOrder (httpOf Limits.default history) ∧
      (docsApp store).ProducesOnWire (httpOf Limits.default history) :=
  ⟨(nodes_adequate execution).1.1, inOrder_httpOf Limits.default history,
    (nodes_adequate execution).1.2⟩

/-- No thread of any node has panicked, and none is stuck. -/
theorem nodes_safe (execution : DbNodesExecution program store history system)
    {node : Nat} {threads : List Expr} {σ : state}
    (at_node : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (nodes_adequate execution).2 node threads σ at_node

/-- Before a response shows the content of a document, a request arrived, at the same node or at
another, that logs in, with the password that the database had for them, a user whom the database
named as a reader of the document. The database had no session when the nodes first started. The
response to a `HEAD` request shows nothing: it has no body. -/
theorem nodes_content_needs_login (execution : DbNodesExecution program store history system)
    (noSessions : ∀ digest : Account.Text, store !! (ascii "sessions", digest) = none)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (sent : httpOf Limits.default history = before ++ .resp requestId response :: after)
    (notFixed : response.body ∉ DocsDb.fixedBodies) (notRefused : ∀ why, response ≠ .refusal why)
    (notHead : response.body = [] → ∀ request : Wandler.Request,
      .req requestId request ∈ before → request.method ≠ ascii "HEAD") :
    ∃ doc : DocsDb.DocName, response.body = (store !! (ascii "contents", doc)).getD [] ∧
      ∃ (loginId : ReqId) (login : Wandler.Request) (user : Account.UserName)
        (text : Account.Text),
        (store !! (ascii "readers/" ++ doc, user)).isSome ∧
        DocsDb.TextAfter (store !! (ascii "passwords", user)) user before text ∧
        Secret.fits text login.body = true ∧
        .req loginId login ∈ before ∧
        login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user] := by
  obtain ⟨⟨_, produces⟩, -⟩ := nodes_adequate execution
  rw [sent] at produces
  exact content_needs_login_of_produces noSessions produces notFixed notRefused notHead

/-- `nodes_content_needs_login`, for what a client has of a response, whether or not the response
ever becomes complete: the connection may be lost after any byte, and the node may crash. -/
theorem nodes_content_needs_login_shown
    (execution : DbNodesExecution program store history system)
    (noSessions : ∀ digest : Account.Text, store !! (ascii "sessions", digest) = none)
    {before after : List StreamEvent} {requestId : ReqId} {now : Bytes}
    (sent : streamOf Limits.default history = before ++ .data requestId now :: after)
    (notFixed : ∀ fixed ∈ DocsDb.fixedBodies, ¬ shownOf before requestId ++ now <+: fixed)
    (notRefused : ∀ why, ¬ shownOf before requestId ++ now <+: (Response.refusal why).body) :
    ∃ doc : DocsDb.DocName,
      shownOf before requestId ++ now <+: (store !! (ascii "contents", doc)).getD [] ∧
      ∃ (loginId : ReqId) (login : Wandler.Request) (user : Account.UserName)
        (text : Account.Text),
        (store !! (ascii "readers/" ++ doc, user)).isSome ∧
        DocsDb.TextAfter (store !! (ascii "passwords", user)) user (wholeOf before) text ∧
        Secret.fits text login.body = true ∧
        .req loginId login ∈ wholeOf before ∧
        login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user] :=
  content_needs_login_of_parts noSessions (nodes_parts execution) sent notFixed notRefused

/-- Once the response to a logout has left a node, a GET request that arrives later with the same
token does not succeed, at that node or at another, in the same run or in a later one. -/
theorem nodes_logout_works (execution : DbNodesExecution program store history system)
    {beforeResponse between afterArrival later : List Event}
    {logoutId getId : ReqId} {logout get : Wandler.Request} {loggedOut response : Response}
    (order : httpOf Limits.default history = beforeResponse ++ .resp logoutId loggedOut ::
      (between ++
      .req getId get :: (afterArrival ++ .resp getId response :: later)))
    (asked : .req logoutId logout ∈ beforeResponse)
    (isLogout : logout.method = ascii "POST" ∧ logout.pathSegments = some [ascii "logout"])
    (succeeded : loggedOut.status = 200)
    (isGet : get.method = ascii "GET")
    (sameToken : Account.tokenOf get = Account.tokenOf logout) :
    response.status ≠ 200 :=
  no_get_after_logout (nodes_adequate execution).1 order asked ⟨isLogout.1, .inl isLogout.2⟩ succeeded isGet sameToken

/-- `nodes_logout_works`, for the request that ends all sessions of the user. -/
theorem nodes_logout_all_works (execution : DbNodesExecution program store history system)
    {beforeResponse between afterArrival later : List Event}
    {logoutId getId : ReqId} {logout get : Wandler.Request} {loggedOut response : Response}
    (order : httpOf Limits.default history = beforeResponse ++ .resp logoutId loggedOut ::
      (between ++
      .req getId get :: (afterArrival ++ .resp getId response :: later)))
    (asked : .req logoutId logout ∈ beforeResponse)
    (isLogout : logout.method = ascii "POST" ∧ logout.pathSegments = some [ascii "logout-all"])
    (succeeded : loggedOut.status = 200)
    (isGet : get.method = ascii "GET")
    (sameToken : Account.tokenOf get = Account.tokenOf logout) :
    response.status ≠ 200 :=
  no_get_after_logout (nodes_adequate execution).1 order asked ⟨isLogout.1, .inr isLogout.2⟩ succeeded isGet sameToken

/-- Once the response to a change of the password has left a node, a login as this user that arrives later, at that
node or at another, succeeds only with a password that fits a text which the new password fits too, or that of another
request for a change. So the password from before is of no use, unless one text fits both. -/
theorem nodes_change_works (execution : DbNodesExecution program store history system)
    {changeId loginId : ReqId} {change login : Wandler.Request} {changed response : Response}
    {user : Account.UserName} {current next : Account.Password}
    (later : ArrivesAfter (httpOf Limits.default history) loginId changeId)
    (asked : .req changeId change ∈ httpOf Limits.default history)
    (told : .resp changeId changed ∈ httpOf Limits.default history)
    (arrived : .req loginId login ∈ httpOf Limits.default history)
    (answered : .resp loginId response ∈ httpOf Limits.default history)
    (isChange : DocsDb.AsksChange change user current next) (succeeded : changed.status = 200)
    (isLogin : login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user])
    (ok : response.status = 200) :
    ∃ (last : Account.Password) (text : Account.Text),
      Secret.fits text last = true ∧ Secret.fits text login.body = true ∧
      (last = next ∨ ∃ (requestId : ReqId) (request : Wandler.Request) (former : Account.Password),
        .req requestId request ∈ httpOf Limits.default history ∧ DocsDb.AsksChange request user former last) :=
  DocsDb.login_after_change (nodes_adequate execution).1.2 (nodes_adequate execution).1.1 later asked told arrived answered
    isChange succeeded isLogin ok

end executions

end github_com.iasakura.wandler.cmd.docsdb

end Perennial
