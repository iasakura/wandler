/-
The connections that the program opens itself: a GooseLang extension [Trusted definitions!].

The state that all nodes share is the history of these connections (`List DialEvent`,
`Wandler/Dial/History.lean`). The state of a node is its run (`Run`), as in the network's extension
for the connections of clients (`Wandler/Net/Impl.lean`). The two extensions share nothing. What is
proved holds for any two runs in their states, so also when a node has the same run in both, which
is how the two histories are to be read together. The other servers are not modelled: they may send
any bytes at any time.

This is a specification of what `tcp/dial.go` may do, for servers that run the same program on
several nodes, each of which may crash and start again:

* `Dial` connects to an address and returns a number that no connection of this run in this history
  has, or fails, or waits. The history has the address that the program asked for. It does not say
  who answered there. If `Dial` fails, the other server may have noticed something, but nothing was
  sent to it. `DialKept` is this operation too. It connects to nothing, but uses a TCP connection again
  that has been connected to that address.
* `Read` returns between 1 and `max` bytes, any bytes, or fails, or waits.
* `Write` sends its data in pieces, each a step of its own, and can fail at any point.
* `Close` closes. After it nothing is received or sent on the connection. `KeepDialed` is this operation
  too. The TCP connection then goes on without the connection of the history (`DialEvent`).
* A crash ends the run. The history stays, and the connections of an earlier run are not used again.
* The nodes have one history. A node can name only the connections of its own run. As for the
  connections of clients, the runs of an execution must have different names: two processes do give
  out the same numbers.

Failure needs no reason. So the model says nothing about liveness, and holds for a network that
drops every connection.

What the history has as sent is what the program gave to the network. The other server may have
received all of it, a part or nothing: only what it answers tells.
-/
module

public import Wandler.Dial.History
public import Perennial.GooseLang.Lang

@[expose] public section

namespace Wandler
open Perennial

@[reducible] def dialExt : GooseExt where
  name := "github.com/iasakura/wandler/tcp/dial"
  Val := Empty
  LocalState := Run
  GlobalState := List DialEvent

section dial
variable [GooseExts] [GoGlobalContext]

/-- The step of the operation `op` with argument `v`, in the run `run`, from the history `h`. -/
def DialStep (op : String) (v : val) (run : Run) (h : List DialEvent) (e' : Expr)
    (h' : List DialEvent) : Prop :=
  match op with
  | "Dial" => ∃ address : GoString, v = #address ∧
      ((h' = h ∧ e' = ExternalOp dialExt.name "Dial" (Val v)) ∨
       (h' = h ∧ e' = Val (PairV #(W64 0) #false)) ∨
       ∃ c : w64, Dial.Fresh h ⟨run, c⟩ ∧ h' = h ++ [.dial ⟨run, c⟩ address] ∧
         e' = Val (PairV #c #true))
  | "Read" => ∃ c max : w64, v = PairV #c #max ∧
      ((h' = h ∧ e' = ExternalOp dialExt.name "Read" (Val v)) ∨
       (h' = h ∧ e' = Val (PairV #(go!"") #false)) ∨
       ∃ data : GoString, data ≠ [] ∧ data.length ≤ max.toNat ∧ Dial.IsOpen h ⟨run, c⟩ ∧
         h' = h ++ [.recv ⟨run, c⟩ data] ∧ e' = Val (PairV #data #true))
  | "Write" => ∃ (c : w64) (data : GoString), v = PairV #c #data ∧
      ((data = [] ∧ h' = h ∧ e' = Val #true) ∨
       (h' = h ∧ e' = Val #false) ∨
       ∃ now later : GoString, data = now ++ later ∧ now ≠ [] ∧ Dial.IsOpen h ⟨run, c⟩ ∧
         h' = h ++ [.send ⟨run, c⟩ now] ∧
         e' = ExternalOp dialExt.name "Write" (Val (PairV #c #later)))
  | "Close" => ∃ c : w64, v = #c ∧ e' = Val #() ∧
      h' = if Dial.IsOpen h ⟨run, c⟩ then h ++ [.close ⟨run, c⟩] else h
  | _ => False

end dial

/-- The extension's semantics. It does not touch the heap. A node keeps no connection across a
crash: its next run is a new one. The first run of a node, whatever its number, starts with the
empty history. -/
instance dial_semantics : ExtSemantics dialExt where
  step := fun _ op v σ run h e' σ' run' h' => σ' = σ ∧ run' = run ∧ DialStep op v run h e' h'
  crash run run' := run' = Run.next run
  initGlobal h := @Eq (List DialEvent) h []

/-- The initial states are satisfiable. -/
example : ∃ (h : dialExt.GlobalState) (run : dialExt.LocalState),
    dial_semantics.initGlobal h ∧ dial_semantics.initLocal run h :=
  ⟨([] : List DialEvent), (⟨0, 0⟩ : Run), rfl, trivial⟩

end Wandler
