/-
# What the application of examples/starter guarantees its clients

The theorem here is about every execution of any number of processes that run `cmd/starter` and use one database
(`DbNodesExecution`, `Wandler/Kv/Nodes.lean`), while each process may crash and start again at any time. `Opens store`
is the only assumption about the database: its tables are empty when the processes first start. `seen history` is what
all clients together see. The words of the theorem are in the first section of `Wandler/Examples/StarterHistory.lean`.

* `kept_values_are_read`: a value that a client was told is kept is what every later `GET` answers, until another `PUT`
  for the same name.

What it does not say: that a request is answered, or answered with 200. A server may answer 503 at any time.
-/
module

public import Wandler.Examples.StarterHistory
public import Wandler.Examples.StarterServer

@[expose] public section

noncomputable section

namespace Wandler.Starter

open Perennial
open Perennial.github_com.iasakura.wandler.cmd.starter (program Assumptions runs)

/-- What clients see of the events `history` of the network: requests and responses. -/
def seen (history : List NetEvent) : List Event := httpOf Limits.default history

/-- The assumption about the database can hold: of an empty one it does. -/
theorem opens_example : Opens ∅ := fun _ _ => GMap.lookup_empty ..

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExtsCrashInterp

variable [GoGlobalContext] [GoLocalContext] [go.Semantics] [Assumptions]
  {store : KvStore} {history : List NetEvent} {system : DistCfg}

/-- **What was kept is read.** A client was told that `value` is kept for `name`. Later a client, the same or another,
sent a `GET` for this name, and got an answer other than 503. If there was no other `PUT` for the name in the meantime,
the answer has this value. -/
theorem kept_values_are_read (execution : DbNodesExecution program store history system) (opens : Opens store)
    {putId getId : ReqId} {name value : Bytes} {get : Request} {response : Response}
    (told : ToldKept (seen history) putId name value) (isLater : ArrivesAfter (seen history) getId putId)
    (arrived : .req getId get ∈ seen history) (isGet : IsGet get name)
    (answered : .resp getId response ∈ seen history) (served : response.status ≠ 503)
    (noOther : NoOtherPut (seen history) putId getId name) :
    response.status = 200 ∧ Says response (valueJson value) :=
  have ⟨wf, produces⟩ := StoredApp.nodes_serve runs opens.stores execution
  kept_is_answered wf produces told isLater arrived isGet answered served noOther

end executions

end Wandler.Starter
