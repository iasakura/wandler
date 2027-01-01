/-
The history with the parts of responses of a server whose connections speak HTTP/1.1 or HTTP/2.

`streamOf` (`Wandler/Http/Stream.lean`) reads every connection as HTTP/1.1, and `historyOf`
(`Wandler/Http/Versions.lean`) reads each in the version that its client speaks, but has no parts.
`streamAllOf` has both. Without the parts it is `historyOf` (`wholeOf_streamAllOf` in
`Wandler/Http/VersionsStreamFacts.lean`).
-/
module

public import Wandler.Http.H2.Stream
public import Wandler.Http.Versions

@[expose] public section

namespace Wandler

/-- What the network event `e` adds to the history with parts, after the events `own` in which octets
were received or sent on its connection.

* The client speaks HTTP/1.1: what `streamOf` reads.
* It speaks HTTP/2, and the server sends: the parts that the frames show.
* Otherwise no part leaves, and `e` adds what it adds to `historyOf`: the client sends, or the
  version is not known, and then the server may not send. -/
noncomputable def versionStreamAt (limits : Limits) (hpack : H2.Compression)
    (own : List NetEvent) (e : NetEvent) : List StreamEvent :=
  match versionOf (received e.conn own), e with
  | .http1, _ => streamAt limits own e
  | .http2, .send c octets => (H2.readingsAfter limits hpack own c).sendParts hpack c octets
  | _, _ => (versionEventsAt limits hpack own e).map .whole

/-- The events with parts of the network events `h`, after `past`. -/
noncomputable def streamAllFrom (limits : Limits) (hpack : H2.Compression) (past : List NetEvent) :
    List NetEvent → List StreamEvent
  | [] => []
  | e :: h =>
    versionStreamAt limits hpack (octetsOn e.conn past) e ++
      streamAllFrom limits hpack (past ++ [e]) h

/-- The history with parts of a history of octets, for a server with the limits `limits` whose
connections speak HTTP/1.1 or HTTP/2, each as its client chooses. -/
noncomputable def streamAllOf (limits : Limits) (hpack : H2.Compression) (h : List NetEvent) :
    List StreamEvent :=
  streamAllFrom limits hpack [] h

end Wandler
