/-
The network as the servers see it: a GooseLang extension [Trusted definitions!].

The state that all nodes share is the history (`List NetEvent`, `Wandler/Http/History.lean`). The
state of a node is its run (`Run`): which node it is, and how often it had started before. Every
step that a client could notice, or cause, is appended to the history. Clients are not modelled:
they may connect at any time and send any bytes.

This is a specification of what `tcp/tcp.go` may do, for servers that run the same program on
several nodes, each of which may crash and start again:

* `Accept` returns a number that no connection of this run has, or fails, or waits. The history
  names the connection by the run and the number (`Conn`).
* `Read` returns between 1 and `max` bytes, any bytes, or fails, or waits.
* `Write` sends its data in pieces. Each piece is a step of its own, so another connection may
  act, and a client may see the first half of a response, before the second half is sent. It
  can fail at any point.
* `RemoteAddr` returns any string: nothing is known of the address of a client.
* `Close` closes. After it nothing is received or sent on the connection.
* A crash ends the run. The history stays, and the next run of the node has the next number, so
  its connections are new ones, whatever numbers `Accept` gives them. On the connections of an
  earlier run nothing is received or sent: no operation of a later run can name them.
* The nodes have one history, in the order in which things happened. A node can name only the
  connections of its own run, so it neither reads nor writes on a connection of another node.

The step of `Accept` takes for granted that the new name is not in the history. For one run this
says that the network layer gives out a number once. For two runs it holds because their names
differ: two processes do give out the same numbers. So the runs of an execution must have
different names. A crash sees to it for the runs of one node. For the nodes it is a condition on
the states that they start in (`NodeFreshStart`, `Wandler/Kv/Nodes.lean`).

Failure needs no reason. So the model says nothing about liveness, and holds for a network that
drops every connection.
-/
module

public import Wandler.Http.History
public import Perennial.GooseLang.Lang

@[expose] public section

namespace Wandler
open Perennial

@[reducible] def tcpExt : GooseExt where
  name := "github.com/iasakura/wandler/tcp"
  Val := Empty
  LocalState := Run
  GlobalState := List NetEvent

section tcp
variable [GooseExts] [GoGlobalContext]

/-- The step of the operation `op` with argument `v`, in the run `run`, from the history `h`. -/
def TcpStep (op : String) (v : val) (run : Run) (h : List NetEvent) (e' : Expr)
    (h' : List NetEvent) : Prop :=
  match op with
  | "Listen" => ∃ addr : GoString, v = #addr ∧ h' = h ∧
      ∃ (l : w64) (ok : Bool), e' = Val (PairV #l #ok)
  | "Accept" => ∃ l : w64, v = #l ∧
      ((h' = h ∧ e' = ExternalOp tcpExt.name "Accept" (Val v)) ∨
       (h' = h ∧ e' = Val (PairV #(W64 0) #false)) ∨
       ∃ c : w64, Fresh h ⟨run, c⟩ ∧ h' = h ++ [.accept ⟨run, c⟩] ∧ e' = Val (PairV #c #true))
  | "Read" => ∃ c max : w64, v = PairV #c #max ∧
      ((h' = h ∧ e' = ExternalOp tcpExt.name "Read" (Val v)) ∨
       (h' = h ∧ e' = Val (PairV #(go!"") #false)) ∨
       ∃ data : GoString, data ≠ [] ∧ data.length ≤ max.toNat ∧ IsOpen h ⟨run, c⟩ ∧
         h' = h ++ [.recv ⟨run, c⟩ data] ∧ e' = Val (PairV #data #true))
  | "Write" => ∃ (c : w64) (data : GoString), v = PairV #c #data ∧
      ((data = [] ∧ h' = h ∧ e' = Val #true) ∨
       (h' = h ∧ e' = Val #false) ∨
       ∃ now later : GoString, data = now ++ later ∧ now ≠ [] ∧ IsOpen h ⟨run, c⟩ ∧
         h' = h ++ [.send ⟨run, c⟩ now] ∧
         e' = ExternalOp tcpExt.name "Write" (Val (PairV #c #later)))
  | "RemoteAddr" => ∃ c : w64, v = #c ∧ h' = h ∧ ∃ addr : GoString, e' = Val #addr
  | "Close" => ∃ c : w64, v = #c ∧ e' = Val #() ∧
      h' = if IsOpen h ⟨run, c⟩ then h ++ [.close ⟨run, c⟩] else h
  | _ => False

end tcp

/-- The extension's semantics. It does not touch the heap. A node keeps no connection across a
crash: its next run is a new one. The first run of a node, whatever its number, starts with the
empty history. -/
instance tcp_semantics : ExtSemantics tcpExt where
  step := fun _ op v σ run h e' σ' run' h' => σ' = σ ∧ run' = run ∧ TcpStep op v run h e' h'
  crash run run' := run' = Run.next run
  initGlobal h := @Eq (List NetEvent) h []

/-- The initial states are satisfiable. -/
example : ∃ (h : tcpExt.GlobalState) (run : tcpExt.LocalState),
    tcp_semantics.initGlobal h ∧ tcp_semantics.initLocal run h :=
  ⟨([] : List NetEvent), (⟨0, 0⟩ : Run), rfl, trivial⟩

end Wandler
