/-
The history with the parts of responses on a connection of HTTP/2.

`Wandler/Http/H2/History.lean` reads the octets of a server as the events of whole messages: a
response is an event when it is complete. Here the same octets are read with the parts that came
before (`StreamEvent`): the header section of a response, and the content of each DATA frame. The
rules of the connection (`Sends`) say which parts a frame shows (`Part`).

On a connection of HTTP/2 the parts of several responses may be mixed.
-/
module

public import Wandler.Http.H2.History
public import Wandler.Http.Stream

@[expose] public section

namespace Wandler.H2

/-- The part `part` of the response on the stream `stream`, as an event of the connection
`connection`. -/
def partEvent (connection : Conn) : (streamAndPart : Nat × Part) → StreamEvent
  | (stream, .head status fields) => .head ⟨connection, stream⟩ { status, fields }
  | (stream, .data content) => .data ⟨connection, stream⟩ content
  | (stream, .ended response) => .whole (.resp ⟨connection, stream⟩ response)

/-- What a frame of the server adds to the history with parts: `sentEvent`, with the parts. -/
def sentParts (connection : Conn) (junk : Bool) (parts : List (Nat × Part)) : List StreamEvent :=
  parts.map (partEvent connection) ++ if junk then [.whole (.junk ⟨connection, 0⟩)] else []

/-- What frames of the server add, one after the other, until one that it may not send: the events
of `sendFrames`, with the parts. -/
noncomputable def framesParts (hpack : Compression) (connection : Conn)
    (reading : Reading hpack.Table) : List (RawFrame × Bytes) → List StreamEvent
  | [] => []
  | (raw, octets) :: frames =>
    if reading.junk then []
    else
      let (next, parts) := sendRaw hpack reading raw octets
      sentParts connection next.junk parts ++ framesParts hpack connection next frames

/-- What octets of the server add to the history with parts: the events of `Reading.send`, with the
parts. -/
noncomputable def Reading.sendParts (hpack : Compression) (connection : Conn)
    (reading : Reading hpack.Table) (octets : Bytes) : List StreamEvent :=
  if reading.junk then []
  else
    let (frames, left) := rawFrames (reading.sent ++ octets)
    framesParts hpack connection { reading with sent := left } frames

end Wandler.H2
