/-
The network as the server sees it: a GooseLang extension [Trusted definitions!].

The state is the history (`List NetEvent`, `Wandler/Http/History.lean`) and nothing else. Every
step that a client could notice, or cause, is appended to it. Clients are not modelled: they
may connect at any time and send any bytes.

This is a specification of what `tcp/tcp.go` may do, for one server process:

* `Accept` returns a connection never seen before, or fails, or waits.
* `Read` returns between 1 and `max` bytes, any bytes, or fails, or waits.
* `Write` sends its data in pieces. Each piece is a step of its own, so another connection may
  act, and a client may see the first half of a response, before the second half is sent. It
  can fail at any point.
* `RemoteAddr` returns any string: nothing is known of the address of a client.
* `Close` closes. After it nothing is received or sent on the connection.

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
  LocalState := Unit
  GlobalState := List NetEvent

section tcp
variable [GooseExts] [GoGlobalContext]

/-- The step of the operation `op` with argument `v`, from the history `h`. -/
def TcpStep (op : String) (v : val) (h : List NetEvent) (e' : Expr) (h' : List NetEvent) : Prop :=
  match op with
  | "Listen" => ∃ addr : GoString, v = #addr ∧ h' = h ∧
      ∃ (l : w64) (ok : Bool), e' = Val (PairV #l #ok)
  | "Accept" => ∃ l : w64, v = #l ∧
      ((h' = h ∧ e' = ExternalOp tcpExt.name "Accept" (Val v)) ∨
       (h' = h ∧ e' = Val (PairV #(W64 0) #false)) ∨
       ∃ c : w64, Fresh h c ∧ h' = h ++ [.accept c] ∧ e' = Val (PairV #c #true))
  | "Read" => ∃ c max : w64, v = PairV #c #max ∧
      ((h' = h ∧ e' = ExternalOp tcpExt.name "Read" (Val v)) ∨
       (h' = h ∧ e' = Val (PairV #(go!"") #false)) ∨
       ∃ data : GoString, data ≠ [] ∧ data.length ≤ max.toNat ∧ IsOpen h c ∧
         h' = h ++ [.recv c data] ∧ e' = Val (PairV #data #true))
  | "Write" => ∃ (c : w64) (data : GoString), v = PairV #c #data ∧
      ((data = [] ∧ h' = h ∧ e' = Val #true) ∨
       (h' = h ∧ e' = Val #false) ∨
       ∃ now later : GoString, data = now ++ later ∧ now ≠ [] ∧ IsOpen h c ∧
         h' = h ++ [.send c now] ∧
         e' = ExternalOp tcpExt.name "Write" (Val (PairV #c #later)))
  | "RemoteAddr" => ∃ c : w64, v = #c ∧ h' = h ∧ ∃ addr : GoString, e' = Val #addr
  | "Close" => ∃ c : w64, v = #c ∧ e' = Val #() ∧
      h' = if IsOpen h c then h ++ [.close c] else h
  | _ => False

end tcp

/-- The extension's semantics. It does not touch the heap. The server keeps nothing across a
crash, and has no local state here. A run starts with the empty history. -/
instance tcp_semantics : ExtSemantics tcpExt where
  step := fun _ op v σ _ h e' σ' _ h' => σ' = σ ∧ TcpStep op v h e' h'
  crash _ _ := True
  initGlobal h := @Eq (List NetEvent) h []

/-- The initial states are satisfiable. -/
example : ∃ (h : tcpExt.GlobalState) (s : tcpExt.LocalState),
    tcp_semantics.initGlobal h ∧ tcp_semantics.initLocal s h := ⟨([] : List NetEvent), (), rfl, trivial⟩

end Wandler
