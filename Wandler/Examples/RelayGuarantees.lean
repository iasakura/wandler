/-
# What the application of examples/relay guarantees

The relay takes items from clients (`PUT /items/NAME`), keeps them in a database, and delivers each to another
server: `POST /items/NAME` at the address `target`, with the value as the body. While a process runs, it tries
again to deliver the items that are not noted as delivered. A client can ask whether an item is delivered
(`GET /items/NAME`).

The theorems here are about every execution of any number of processes that run `cmd/relay` and use one
database (`ServiceExecution`, `Wandler/Service/Machine.lean`), while each process may crash and start again at
any time, and while deliveries run in threads of their own. The assumptions:

* `Opens store`: the tables of the database are empty when the processes first start;
* every process is started with settings that name `target` as the server to deliver to (`targetOf`).

`seen history` is what all clients together see. `exchanges dialed` is what the network carried on the
connections that the processes opened to other servers, one `Exchange` for each connection: its address, what
was sent, and what was received. The words of the theorems are in `Wandler/Examples/RelayFacts.lean`.

* `sends_only_handed_in`: on every connection to another server, an item that a client handed in was sent, or
  the start of it, to `target`, and nothing else.
* `one_value_for_a_name`: what was sent on two connections is explained by two items that have the same value
  if they have the same name.
* `delivered_means_taken`: if a client was told that an item is delivered, then an item with this name was
  sent whole to `target`, and the answer to it is a response with the status 200.
* `safe`: no thread of any process has panicked, and none is stuck. This includes the threads of deliveries,
  and the thread that tries them again.

What they do not say:

* that an item is delivered at all, or that a request is answered. A process may stop at any time, and the
  other server may not answer. An item may also be sent more than once. What is proved is that no item is
  forgotten, and this is about the database and not about an execution: in every database that holds a state of
  the model, as each transaction of the program leaves it, the table `waiting` has the name of each item that a
  `GET` finds pending (`Stores.pending_waits` in `Wandler/Examples/RelayStores.lean`). The processes read this
  table again and again to find what to deliver. That they do is in the code, and tested.
* that the client has got the answer 202 before its item is sent. The item is sent after the database has
  taken it; the answer may leave later, or not at all if the process stops.
* `one_value_for_a_name` does not use that two items with different values are written as different
  requests. That is so for HTTP/1.1, but it is not proved here.
-/
module

public import Wandler.App.ServiceNodes
public import Wandler.Examples.RelayFacts
public import Wandler.Examples.RelayServer

@[expose] public section

noncomputable section

namespace Wandler.Relay

open Perennial
open Perennial.github_com.iasakura.wandler.cmd.relay (program Assumptions runs)

/-- What clients see of the events `history` of the network: requests and responses. -/
def seen (history : List NetEvent) : List Event := httpOf Limits.default history

/-- The assumption about the database can hold: of an empty one it does. -/
theorem opens_example : Opens ∅ := fun _ _ => GMap.lookup_empty ..

section executions
attribute [local instance] serviceExts serviceExtsSemantics serviceExtsInterp serviceExts_hasTcp
  serviceExts_hasKv serviceExts_hasDial serviceExts_hasClock serviceExts_hasReflect
  serviceExts_hasSettings serviceExts_hasSecret serviceExtsCrashInterp

variable [GoGlobalContext] [GoLocalContext] [go.Semantics] [Assumptions]
  {target : Bytes} {store : KvStore} {history : List NetEvent} {dialed : List DialEvent}
  {system : DistCfg}

/-- **Only what was handed in is sent.** On every connection that a process opened to another server, it
sent an item that a client had handed in, or the start of it, to the server at `target`, and nothing else. -/
theorem sends_only_handed_in
    (execution : ServiceExecution program (targetOf · = target) store history dialed system)
    (opens : Opens store) {exchange : Exchange} (opened : exchange ∈ exchanges dialed) :
    ∃ item : Item, Sends target exchange item ∧ HandedIn (seen history) item :=
  have ⟨_, produces⟩ := (stored target).nodes_serve (runs target) opens.stores execution
  sends_handed_in produces opened

/-- **One value for a name.** What was sent on two connections is explained by two items that have the same
value if they have the same name. So no name is delivered with two values. -/
theorem one_value_for_a_name
    (execution : ServiceExecution program (targetOf · = target) store history dialed system)
    (opens : Opens store) {exchange exchange' : Exchange} (opened : exchange ∈ exchanges dialed)
    (opened' : exchange' ∈ exchanges dialed) :
    ∃ item item' : Item, Sends target exchange item ∧ Sends target exchange' item' ∧
      (item.name = item'.name → item.value = item'.value) :=
  have ⟨_, produces⟩ := (stored target).nodes_serve (runs target) opens.stores execution
  same_name_same_value produces opened opened'

/-- **"Delivered" means that the other server took the item.** If a client was told that the item `name` is
delivered, then on some connection an item with this name was sent whole to the server at `target`, and what
came back there is a response with the status 200. -/
theorem delivered_means_taken
    (execution : ServiceExecution program (targetOf · = target) store history dialed system)
    (opens : Opens store) {name : Bytes} (told : ToldDelivered (seen history) name) :
    ∃ (value : Bytes), ∃ exchange ∈ exchanges dialed, Taken target exchange ⟨name, value⟩ :=
  have ⟨wf, produces⟩ := (stored target).nodes_serve (runs target) opens.stores execution
  told_delivered_was_taken wf produces told

/-- **No thread panics or is stuck**, in any process: not the threads that serve connections, and not the
threads of deliveries. -/
theorem safe
    (execution : ServiceExecution program (targetOf · = target) store history dialed system)
    (opens : Opens store) {node : Nat} {threads : List Expr} {σ : state}
    (at_node : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (stored target).nodes_safe (runs target) opens.stores execution at_node

end executions

end Wandler.Relay
