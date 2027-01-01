/-
What the program does on the connections that it opens itself, to other servers.

* `DialEvent` is one step of the network on these connections: one opened, bytes sent or received,
  one closed. They are in one list for the whole program, as the steps on the connections of clients
  are (`NetEvent`, `Wandler/Http/History.lean`), and in another list than those. So `httpOf`, which
  reads the requests and the responses off a `List NetEvent`, does not see them.
* `exchanges` is the same by connection: to which address each was opened, and what was sent and
  received on it so far.

Two lists do not say which of two events in different lists came first. The theorems about a program
say it in another way: they hold of both lists at any moment of an execution. "If the response has
left, the other server has answered" then says that the answer came first, because it holds at the
moment when the response leaves.
-/
module

public import Wandler.Http.History

@[expose] public section

namespace Wandler

/-- One step on the connections that the program opened. A connection has the name `Conn` of a
client's: the run of the server that opened it, and a number. It is a name in this history only: a
connection of a client may have the same. -/
inductive DialEvent where
  /-- The program connected to `address`. Who answers there is not known. -/
  | dial (c : Conn) (address : Bytes)
  | recv (c : Conn) (data : Bytes)
  | send (c : Conn) (data : Bytes)
  | close (c : Conn)
deriving Repr, DecidableEq

def DialEvent.conn : DialEvent → Conn
  | .dial c _ | .recv c _ | .send c _ | .close c => c

namespace Dial

/-- `c` has not been used yet: nothing ever happened on it. -/
def Fresh (h : List DialEvent) (c : Conn) : Prop := ∀ e ∈ h, e.conn ≠ c

/-- The program opened `c`, and has not closed it. -/
def IsOpen (h : List DialEvent) (c : Conn) : Prop :=
  (∃ address, .dial c address ∈ h) ∧ .close c ∉ h

instance (h : List DialEvent) (c : Conn) : Decidable (IsOpen h c) :=
  have : Decidable (∃ address, .dial c address ∈ h) :=
    decidable_of_iff (h.any fun | .dial c' _ => c' = c | _ => false) <| by
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨e, he, hc⟩
        cases e <;> simp at hc
        exact ⟨_, hc ▸ he⟩
      · rintro ⟨address, he⟩
        exact ⟨_, he, by simp⟩
  inferInstanceAs (Decidable (_ ∧ _))

/-- Everything received on `c`. -/
def received (c : Conn) : List DialEvent → Bytes
  | [] => []
  | .recv c' d :: h => if c' = c then d ++ received c h else received c h
  | _ :: h => received c h

/-- Everything sent on `c`. -/
def sent (c : Conn) : List DialEvent → Bytes
  | [] => []
  | .send c' d :: h => if c' = c then d ++ sent c h else sent c h
  | _ :: h => sent c h

end Dial

/-- What happened so far on one connection that the program opened. -/
structure Exchange where
  address : Bytes
  sent : Bytes
  received : Bytes
deriving Repr, DecidableEq

/-- What happened on each connection that the program opened, the one that it opened first first. -/
def exchanges (h : List DialEvent) : List Exchange :=
  h.filterMap fun
    | .dial c address => some ⟨address, Dial.sent c h, Dial.received c h⟩
    | _ => none

end Wandler
