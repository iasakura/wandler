/-
What the program does on the connections that it opens itself, to other servers.

* `DialEvent` is one step of the network on these connections: one opened, bytes sent or received,
  one closed. They are in one list for the whole program, as the steps on the connections of clients
  are (`NetEvent`, `Wandler/Http/History.lean`), and in another list than those. So `httpOf`, which
  reads the requests and the responses off a `List NetEvent`, does not see them.
* `exchanges` is the same by connection: to which address each was opened, and what was sent and
  received on it so far.

A connection of this list is not always a TCP connection of its own: see `DialEvent`.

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
connection of a client may have the same.

**What a connection is here**: the use of a TCP connection, or of TLS on one, for one request and its
answer. It lasts from `tcp.Dial`, `tcp.DialTLS` or `tcp.DialKept` until `tcp.CloseDialed` or
`tcp.KeepDialed`. `KeepDialed` keeps the TCP connection, and `DialKept` uses it again, as another connection
`c`. So there may be many connections `c` on one TCP connection, one after the other.

What is recorded: the address of each `c`, and what the program sent and received from its `dial` to its
`close`.

What is not recorded:

* whether two connections `c` were on the same TCP connection. So `dial` need not mean that one was opened
  on the network then, nor `close` that one has ended.
* what the other server sent and the program never received. If `DialKept` finds something like that on a
  TCP connection, it closes that one, and no `c` has it. But what arrives after it has looked is the first
  that the new `c` receives, also if the server sent it earlier, as more than an answer to a request on an
  earlier `c`. Nothing in the history shows that.

For a program that calls `KeepDialed` only as the rule `tcp.wp_KeepDialed` says
(`Wandler/Proof/Keep.lean`), every request on the same TCP connection had its whole answer before the next
`dial`. Then a server that speaks HTTP/1.1 as RFC 9112 says has sent nothing else, and what `c` received is
its answer to what was sent on `c`. That the server does so is not a part of any theorem. Without
`KeepDialed`, each `c` is a TCP connection of its own. -/
inductive DialEvent where
  /-- The program has a connection to `address`. Who answers there is not known. -/
  | dial (c : Conn) (address : Bytes)
  | recv (c : Conn) (data : Bytes)
  | send (c : Conn) (data : Bytes)
  /-- The program is done with `c`. -/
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

/-- What happened so far on one connection that the program opened, which is one use of a TCP connection
(`DialEvent`). -/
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
