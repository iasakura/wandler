/-
Several processes of the program `cmd/gate/main.go`, each of which may crash and start again.

The theorems of `Wandler/Examples/GateServer.lean` are about one process that does not crash. These
are about any number of them, the nodes, each of which may crash and start again at any time
(`ServiceExecution`, Wandler/Service/Machine.lean). They do not mention Iris. `history` is the
record of the clients' connections of all the nodes and all their runs together, and `dialed` that
of the connections that all of them opened, each in the order in which things happened:

* `nodes_correct`: the HTTP history is well-formed and in the order of HTTP/1.1, and there is one
  run of the model `gateApp` that has this history and made the calls which the network carried.
  The model is that of one server: a client cannot tell several nodes from one.
* `nodes_safe`: no thread of any node panics or gets stuck.
* `nodes_shown_only_if_approved`: a response with the status 200 was sent only after the other
  server had said yes to the token of its request. `nodes_approved_each_time`: it said so on a
  connection that no other such response has, of any node.
* `nodes_sends_only_tokens`: no node sends anything to other servers but tokens of requests that
  arrived, and only to `localhost:8081`.

The machine of these executions has a database too. `cmd/gate` does not use it, and its model has no
state of its own, so the database may hold anything. The proof about the program is the one for one
process (`wp_program`): it uses only what all nodes share. A call that a crash interrupts stays
without an answer in the model, and its request without a response.

The facts about the model are stated first, for any history and any calls that the model has: they
do not depend on the kind of execution.
-/
module

public import Wandler.Examples.GateServer
public import Wandler.Service.Adequacy

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.gate

/-! ## What holds of every history of the model -/

section model
variable {history : List Event} {carried : List Exchange}

/-- `approved_each_time`, for any history that clients may see while the network carries `carried`
for the calls of the model. -/
theorem approved_each_time_of_produces
    (produces : planApp.ProducesWithCalls WithCalls.calls history carried) :
    ∃ connectionOf : ReqId → Nat,
      (∀ requestId : ReqId, Shown history requestId →
        ∃ (request : Wandler.Request) (token : Bytes),
          .req requestId request ∈ history ∧
          request.header (ascii "token") = [token] ∧
          carried[connectionOf requestId]? =
            some ⟨ascii "localhost:8081", token ++ ascii "\n", ascii "yes\n"⟩) ∧
      ∀ requestId requestId' : ReqId, Shown history requestId → Shown history requestId' →
        connectionOf requestId = connectionOf requestId' → requestId = requestId' := by
  obtain ⟨trace, state, pending, run, rfl, carries⟩ := produces
  have approved : ∀ requestId : ReqId, ∃ number : Nat,
      Shown (wire (httpEvents trace)) requestId →
      ∃ (request : Wandler.Request) (token : Bytes),
        .req requestId request ∈ httpEvents trace ∧ request.header (ascii "token") = [token] ∧
        Performed trace requestId (.start (Gate.question (ascii "localhost:8081") token))
          (.started number) ∧
        state.calls[number]? =
          some ⟨Gate.question (ascii "localhost:8081") token, .answered Gate.yes⟩ := by
    intro requestId
    by_cases shown : Shown (wire (httpEvents trace)) requestId
    · obtain ⟨response, sent, isShown⟩ := shown
      obtain ⟨before, after, split⟩ := List.append_of_mem sent
      obtain ⟨before', answer, after', answers, -, rfl, -⟩ := wire_split split
      rw [Response.onWire_status] at isShown
      obtain ⟨request, token, number, found⟩ :=
        Gate.shown_only_if_approved run (requestId := requestId) (by rw [answers]; simp) isShown
      exact ⟨number, fun _ => ⟨request, token, found⟩⟩
    · exact ⟨0, fun h => absurd h shown⟩
  obtain ⟨connectionOf, approved⟩ := Classical.axiomOfChoice approved
  refine ⟨connectionOf, fun requestId shown => ?_, fun requestId requestId' shown shown' same => ?_⟩
  · obtain ⟨request, token, arrived, isToken, -, called⟩ := approved requestId shown
    refine ⟨request, token, mem_wire_req.2 arrived, isToken, ?_⟩
    obtain ⟨⟨address, sent, received⟩, here, carries⟩ := forall₂_nth carries called
    obtain ⟨rfl, -, answered⟩ := carries
    obtain ⟨rfl, rfl⟩ := answered _ rfl
    exact here
  · obtain ⟨_, _, -, -, started, -⟩ := approved requestId shown
    obtain ⟨_, _, -, -, started', -⟩ := approved requestId' shown'
    rw [← same] at started'
    exact App.Run.started_once run started started'

/-- `sends_only_tokens`, for any history that clients may see while the network carries `carried`
for the calls of the model. -/
theorem sends_only_tokens_of_produces
    (produces : planApp.ProducesWithCalls WithCalls.calls history carried)
    {exchange : Exchange} (opened : exchange ∈ carried) :
    exchange.address = ascii "localhost:8081" ∧
    ∃ (requestId : ReqId) (request : Wandler.Request) (token : Bytes),
      .req requestId request ∈ history ∧
      request.header (ascii "token") = [token] ∧ exchange.sent <+: token ++ ascii "\n" := by
  obtain ⟨trace, state, pending, run, rfl, carries⟩ := produces
  obtain ⟨called, made, carries⟩ := forall₂_left carries opened
  obtain ⟨requestId, request, token, arrived, isToken, asked⟩ := Gate.asks_only_tokens run made
  have address := carries.address
  have message := carries.message
  rw [asked] at address message
  exact ⟨address, requestId, request, token, mem_wire_req.2 arrived, isToken, message⟩

end model

/-! ## Every execution of several nodes -/

section executions
attribute [local instance] serviceExts serviceExtsSemantics serviceExtsInterp serviceExts_hasTcp
  serviceExts_hasKv serviceExts_hasDial serviceExts_hasClock serviceExts_hasReflect
  serviceExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {store : KvStore} {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}

theorem nodes_adequate (execution : ServiceExecution program store history dialed system) :
    (Wf (httpOf Limits.default history) ∧
      planApp.ProducesWithCalls WithCalls.calls (httpOf Limits.default history)
        (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread := by
  refine App.adequacy_service () _ _ Limits.default program store (fun _ _ => True) trivial
    (fun {hG} names sameContext => ?_) execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  iintro Hhttp Happ Hcalls - Hgs
  iapply wp_program names $$ Hhttp Happ Hcalls Hgs

/-- What clients see of all the nodes together is what the framework promises to every application
(`Wf`), the order of HTTP/1.1 (`InOrder`) and what the model allows, in a run whose calls are the
connections that the nodes opened (`App.ProducesWithCalls`). -/
theorem nodes_correct (execution : ServiceExecution program store history dialed system) :
    Wf (httpOf Limits.default history) ∧ InOrder (httpOf Limits.default history) ∧
      planApp.ProducesWithCalls WithCalls.calls (httpOf Limits.default history)
        (exchanges dialed) :=
  ⟨(nodes_adequate execution).1.1, inOrder_httpOf Limits.default history,
    (nodes_adequate execution).1.2⟩

/-- No thread of any node has panicked, and none is stuck. -/
theorem nodes_safe (execution : ServiceExecution program store history dialed system)
    {node : Nat} {threads : List Expr} {σ : state}
    (at_node : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (nodes_adequate execution).2 node threads σ at_node

/-- Each request that got the document, at any node, has a connection to `localhost:8081` of its
own, the one with the number `connectionOf requestId` among the connections that the nodes opened.
There a node sent the token of this request and a newline, and received "yes" and a newline, and
nothing else. So no approval is used twice. -/
theorem nodes_approved_each_time
    (execution : ServiceExecution program store history dialed system) :
    ∃ connectionOf : ReqId → Nat,
      (∀ requestId : ReqId, Shown (httpOf Limits.default history) requestId →
        ∃ (request : Wandler.Request) (token : Bytes),
          .req requestId request ∈ httpOf Limits.default history ∧
          request.header (ascii "token") = [token] ∧
          (exchanges dialed)[connectionOf requestId]? =
            some ⟨ascii "localhost:8081", token ++ ascii "\n", ascii "yes\n"⟩) ∧
      ∀ requestId requestId' : ReqId, Shown (httpOf Limits.default history) requestId →
        Shown (httpOf Limits.default history) requestId' →
        connectionOf requestId = connectionOf requestId' → requestId = requestId' :=
  approved_each_time_of_produces (nodes_adequate execution).1.2

/-- If a response with the status 200 has left a node, its request had one token, and the server
at `localhost:8081` has answered "yes" to it. -/
theorem nodes_shown_only_if_approved
    (execution : ServiceExecution program store history dialed system)
    {requestId : ReqId} {response : Response}
    (sent : .resp requestId response ∈ httpOf Limits.default history)
    (isShown : response.status = 200) :
    ∃ (request : Wandler.Request) (token : Bytes),
      .req requestId request ∈ httpOf Limits.default history ∧
      request.header (ascii "token") = [token] ∧
      { address := ascii "localhost:8081", sent := token ++ ascii "\n",
        received := ascii "yes\n" } ∈ exchanges dialed :=
  let ⟨_, approved, _⟩ := nodes_approved_each_time execution
  let ⟨request, token, arrived, isToken, here⟩ := approved requestId ⟨response, sent, isShown⟩
  ⟨request, token, arrived, isToken, List.mem_of_getElem? here⟩

/-- On every connection that a node opened, it has sent a token of a request that had arrived, at
that node or at another, and a newline, or the start of that, and only to `localhost:8081`. -/
theorem nodes_sends_only_tokens
    (execution : ServiceExecution program store history dialed system)
    {exchange : Exchange} (opened : exchange ∈ exchanges dialed) :
    exchange.address = ascii "localhost:8081" ∧
    ∃ (requestId : ReqId) (request : Wandler.Request) (token : Bytes),
      .req requestId request ∈ httpOf Limits.default history ∧
      request.header (ascii "token") = [token] ∧ exchange.sent <+: token ++ ascii "\n" :=
  sends_only_tokens_of_produces (nodes_adequate execution).1.2 opened

end executions

end github_com.iasakura.wandler.cmd.gate

end Perennial
