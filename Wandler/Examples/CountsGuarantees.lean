/-
What clients of `cmd/counts` can rely on, in every execution of any number of its processes that use one
database, which may crash and start again at any time.

This file is for readers who want to know what was proved. Each theorem speaks only of requests and of
answers that clients see. Its words are defined in the first section of `Wandler/Examples/CountsHistory.lean`,
and `numbersOf` in `Wandler/Examples/Counts.lean`.

What the theorems assume:

* `execution`: clients and the program have done what `history` says, by the operational semantics of Go, of
  the network and of the database (`DbNodesExecution`, `Wandler/Kv/Nodes.lean`).
* `opens`: when the program first starts, the table `files` of the database is empty.

`seen history` is what clients see, in terms of HTTP: requests that have arrived to their end, and responses
to them that left whole, at all nodes together. Each connection is read in the version of HTTP that its client
speaks, HTTP/1.1 or HTTP/2 (`uploadsAllOf`). A request of which only a part has arrived is not in it.

What the theorems say:

* `puts_are_counted`: a client that puts a file and gets a 200 gets the numbers of lines and bytes of the whole
  file, however long it is and in whatever pieces it arrived.
* `gets_are_of_whole_files`: the numbers that a client gets for a name are those of a whole file that a client
  has put under this name, and not of one that was replaced before the client asked, whichever nodes answer
  and whatever crashed in between.
* `counted_files_stay`: once a client was told the numbers of its file, nobody who asks later is told that there is
  no file.
* `cut_files_get_errors`: what a client gets before its file has arrived to its end is an error. So nobody is told
  numbers of a part of a file.

What they do not say: that a request is answered, or answered with 200. A server may answer 503 at any time.
-/
module

public import Wandler.Examples.CountsHistory
public import Wandler.Examples.CountsServer

@[expose] public section

noncomputable section

namespace Wandler.Counts

open Perennial
open Perennial.github_com.iasakura.wandler.cmd.counts
  (program Assumptions limits nodes_serve nodes_serve_whole)

/-- What clients see of the events `history` of the network: requests and responses, all of them whole. -/
def seen (history : List NetEvent) : List Event := wholeOf (streamIn (uploadsAllOf limits H2.hpack history))

/-- A database without any table is such a database. -/
theorem opens_example : Opens ∅ := fun _ => GMap.lookup_empty _

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExtsCrashInterp

variable [GoGlobalContext] [GoLocalContext] [go.Semantics] [Assumptions]
  {store : KvStore} {history : List NetEvent} {system : DistCfg} {putId getId : ReqId}
  {put get : Request} {response : Response} {name : FileName}

/-- **The numbers are those of the whole file**, if the answer to a `PUT` is 200. -/
theorem puts_are_counted (execution : DbNodesExecution program store history system) (opens : Opens store)
    (isPut : IsPut put name) (answered : Answered (seen history) putId put response)
    (ok : response.status = 200) : Says response (numbersOf put.body) :=
  have ⟨wf, produces⟩ := nodes_serve_whole execution opens
  put_says wf produces isPut answered ok

/-- **A client that asks gets the numbers of a whole file, which is up to date.** The file is the body of `put`, a
`PUT` that has arrived to its end. It is up to date: no client was told, before the `GET` came, that a file
`later` is counted which came after the answer to `put`. -/
theorem gets_are_of_whole_files (execution : DbNodesExecution program store history system)
    (opens : Opens store) (isGet : IsGet get name) (answered : Answered (seen history) getId get response)
    (ok : response.status = 200) :
    ∃ (putId : ReqId) (put : Request), .req putId put ∈ seen history ∧ IsPut put name ∧
      Says response (numbersOf put.body) ∧
      ∀ (laterId : ReqId) (later : Request), Counted (seen history) laterId later name →
        ArrivesAfter (seen history) getId laterId → ¬ ArrivesAfter (seen history) laterId putId :=
  have ⟨wf, produces⟩ := nodes_serve_whole execution opens
  get_says wf produces isGet answered ok

/-- **What was counted stays.** A `GET` that is sent after a client was told the numbers of its file does not get a
404. -/
theorem counted_files_stay (execution : DbNodesExecution program store history system)
    (opens : Opens store) (isGet : IsGet get name) (answered : Answered (seen history) getId get response)
    (counted : Counted (seen history) putId put name) (isLater : ArrivesAfter (seen history) getId putId) :
    response.status ≠ 404 :=
  have ⟨wf, produces⟩ := nodes_serve_whole execution opens
  get_found wf produces isGet answered counted isLater

/-- **A file that is cut gets no numbers.** `left` is what the server has sent of a response to a request that has
not arrived to its end. -/
theorem cut_files_get_errors (execution : DbNodesExecution program store history system)
    (opens : Opens store) {requestId : ReqId} {left : Seen}
    (sent : .early requestId left ∈ uploadsAllOf limits H2.hpack history) :
    left.head.status = 400 ∨ left.head.status = 404 ∨ left.head.status = 405 ∨
      left.head.status = 413 :=
  early_refused (nodes_serve execution opens).2 sent

end executions

end Wandler.Counts
