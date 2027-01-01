/-
The HTTP history of a server whose connections speak HTTP/1.1 or HTTP/2.

Without TLS, the version of a connection is in the octets that the client sends first: a client
that speaks HTTP/2 begins with the connection preface (RFC 9113, 3.4), and no request of HTTP/1.1
begins with it. `versionOf` reads the version off the octets received so far.

`historyOf` is the history of such a server. It reads each connection by itself: a connection of
HTTP/1.1 as `httpOf` does, and one of HTTP/2 as `h2Of` does. Until the version of a connection is
known, nothing is read of what the client has sent on it, and the server may send nothing on it.

What is proved is in `Wandler/Http/VersionsFacts.lean`: the history of a connection in `historyOf`
is what `httpOf` or `h2Of` reads of that connection alone, and a history is well-formed exactly if
it is so for each connection.
-/
module

public import Wandler.Http.H2.HistoryFacts

@[expose] public section

namespace Wandler

/-- The connection of an event. -/
def Event.conn : Event → Conn
  | .req i _ | .bad i _ | .resp i _ | .junk i => i.conn

/-- The version of HTTP that a connection speaks, as far as the octets of the client say. -/
inductive Version where
  /-- The octets are the start of the connection preface of HTTP/2, and not all of it. They may
  also be the start of a request of HTTP/1.1. -/
  | undecided
  | http1
  | http2
deriving Repr, DecidableEq

/-- RFC 9113, 3.4: "In HTTP/2, each endpoint is required to send a connection preface as a final
confirmation of the protocol in use … The client connection preface starts with a sequence of 24
octets". A client that starts with them speaks HTTP/2 ("prior knowledge"), and one whose octets
differ from them speaks HTTP/1.1. -/
def versionOf (received : Bytes) : Version :=
  if H2.clientPreface <+: received then .http2
  else if received <+: H2.clientPreface then .undecided
  else .http1

/-- Whether octets are received or sent on the connection `c` in this network event. -/
def NetEvent.carries (c : Conn) : NetEvent → Bool
  | .recv other _ | .send other _ => other = c
  | .accept _ | .close _ => false

/-- The events of `h` in which octets are received or sent on the connection `c`, in order. That a
connection is accepted or closed says nothing about its HTTP history. -/
def octetsOn (c : Conn) (h : List NetEvent) : List NetEvent := h.filter (·.carries c)

/-- What the network event `e` adds to the HTTP history, after the events `own` in which octets
were received or sent on its connection.

* The version is known: what `httpOf` or `h2Of` adds.
* `e` decides the version: all that `httpOf` or `h2Of` reads of the connection so far. Nothing was
  read of it before.
* The version is not known after `e` either: nothing, if `e` is of the client. The server may not
  send before it knows the version: it could not say what it sends. -/
noncomputable def versionEventsAt (limits : Limits) (hpack : H2.Compression)
    (own : List NetEvent) (e : NetEvent) : List Event :=
  match versionOf (received e.conn own), versionOf (received e.conn (own ++ [e])) with
  | .http1, _ => eventsAt limits own e
  | .http2, _ => H2.h2From limits hpack (H2.readingsAfter limits hpack own) [e]
  | .undecided, .http1 => httpOf limits (own ++ [e])
  | .undecided, .http2 => H2.h2Of limits hpack (own ++ [e])
  | .undecided, .undecided =>
    match e with
    | .send c _ => [.junk ⟨c, 0⟩]
    | _ => []

/-- The HTTP events of the network events `h`, after `past`. -/
noncomputable def historyFrom (limits : Limits) (hpack : H2.Compression) (past : List NetEvent) :
    List NetEvent → List Event
  | [] => []
  | e :: h =>
    versionEventsAt limits hpack (octetsOn e.conn past) e ++
      historyFrom limits hpack (past ++ [e]) h

/-- The HTTP history of a history of octets, for a server with the limits `limits` whose
connections speak HTTP/1.1 or HTTP/2, each as its client chooses. -/
noncomputable def historyOf (limits : Limits) (hpack : H2.Compression) (h : List NetEvent) :
    List Event :=
  historyFrom limits hpack [] h

/-- The server has sent on `c` before it knew the version of `c`. -/
def SentEarly (c : Conn) (h : List NetEvent) : Prop :=
  ∃ before data after, h = before ++ .send c data :: after ∧
    versionOf (received c before) = .undecided

end Wandler
