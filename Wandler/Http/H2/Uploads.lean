/-
The history with the requests that are arriving on a connection of HTTP/2.

`Wandler/Http/H2/History.lean` has a request when it is complete. A server that calls the handler
when the header section has arrived reads the content while it arrives, and may answer before it is
complete. Here the same octets are read as the history of such a server (`UploadEvent` in
`Wandler/Http/Uploads.lean`). RFC 9113, 8.1: "A server can send a complete response prior to the
client sending an entire request if the response does not depend on any portion of the request that
has not been sent and received."

The rules of the connection stay as they are. `Receives` says what a frame of the client does.
`Sends` lets a server answer a request that is complete, and here it is asked about the connection
as it would be if the requests that are arriving were complete (`ClientSide.completed`).

When the server begins to answer a request that is arriving, the request is over: what the client
still sends of it is discarded, as after END_STREAM, and the request never becomes a `req` of the
history. All parts of this response are `early`, also those that leave after the client has sent the
rest. So a request is either a `req`, or it has an early answer, and not both.
-/
module

public import Wandler.Http.H2.Stream
public import Wandler.Http.H2.HistoryFacts
public import Wandler.Http.Uploads

@[expose] public section

namespace Wandler.H2

variable {Table : Type}

/-! ## A request that is arriving -/

/-- `r` is what has arrived of a request: its header section is `fields`, and `content` is what has
arrived of its content. With some content, it is a request that a server with the limits `limits`
serves. That content may be another one than what follows: `r` says only what the header section
says. -/
def Begins (limits : Limits) (fields : List Field) (content : Bytes) (r : Request) : Prop :=
  ∃ whole : Request, Arrives limits fields whole.body (.ok whole) ∧ r = { whole with body := content }

open Classical in
/-- What has arrived of a request, if it may be one that Wandler serves (`Begins`). -/
noncomputable def beginning (limits : Limits) (fields : List Field) (content : Bytes) :
    Option Request :=
  if h : ∃ r, Begins limits fields content r then some h.choose else none

/-- What a frame on the stream `stream` shows of a request that is not complete: what has arrived of
it, if the frame has added to it. `before` and `after` are the client's side before the frame and
after it. -/
noncomputable def arrivingEvents (limits : Limits) (connection : Conn) (stream : Nat)
    (before after : ClientSide Table) : List UploadEvent :=
  if after.requests stream = before.requests stream then []
  else
    match after.requests stream with
    | some (.started fields content) =>
      (beginning limits fields content).toList.map (.arriving ⟨connection, stream⟩)
    | _ => []

/-- What frames of the client add, one after the other, until a connection error: the events of
`receiveFrames`, with the requests that are arriving. -/
noncomputable def framesUploads (limits : Limits) (hpack : Compression) (connection : Conn)
    (reading : Reading hpack.Table) : List (RawFrame × Bytes) → List UploadEvent
  | [] => []
  | (raw, _) :: frames =>
    if reading.failed then []
    else
      let (next, arrived) := receiveRaw limits hpack reading raw
      arrived.toList.map (fun message => .stream (.whole (arrivedEvent connection message))) ++
        arrivingEvents limits connection raw.stream reading.state.client next.state.client ++
        framesUploads limits hpack connection next frames

/-- What octets of the client add: the events of `Reading.receive`, with the requests that are
arriving. -/
noncomputable def Reading.receiveUploads (limits : Limits) (hpack : Compression) (connection : Conn)
    (reading : Reading hpack.Table) (octets : Bytes) : List UploadEvent :=
  if reading.failed then []
  else
    let arrived : Reading hpack.Table :=
      { reading with received := reading.received ++ octets }.afterPreface
    if arrived.failed || !arrived.prefaced then []
    else
      let (frames, left) := rawFrames arrived.received
      framesUploads limits hpack connection { arrived with received := left } frames

/-! ## The responses -/

/-- What the octets of a connection have been read as, for a server that may answer a request before
it is complete. -/
structure Uploading (Table : Type) where
  /-- The state of the connection. -/
  reading : Reading Table
  /-- What has left of every response that began when its request was not complete. -/
  early : Nat → Option Seen := fun _ => none

/-- A connection that is accepted. -/
def Uploading.initial (hpack : Compression) : Uploading hpack.Table :=
  { reading := .initial hpack }

/-- The request of the stream is arriving: it has begun, and is not complete. -/
def ClientSide.isArriving (client : ClientSide Table) (stream : Nat) : Bool :=
  match client.requests stream with
  | some (.started _ _) => true
  | _ => false

/-- The client's side as it would be if every request that is arriving, and may be one that Wandler
serves, were complete with what has arrived. -/
noncomputable def ClientSide.completed (limits : Limits) (client : ClientSide Table) :
    ClientSide Table :=
  { client with
    requests := fun stream =>
      match client.requests stream with
      | some (.started fields content) =>
        match beginning limits fields content with
        | some r => some (.ended r.method)
        | none => some (.started fields content)
      | other => other }

/-- What has left of a response, if `seen` had left before the part. -/
def seenWith (seen : Option Seen) : Part → Option Seen
  | .head status fields => some { head := { status, fields }, content := [], ended := false }
  | .data content => seen.map fun before => { before with content := before.content ++ content }
  | .ended response => some (.complete response)

/-- The events of the parts that a frame of the server shows, and what has left of the early answers
after it. A part is early if the request of its stream is arriving, or if another part of the same
response was early. -/
def partEvents (connection : Conn) (client : ClientSide Table) (early : Nat → Option Seen) :
    List (Nat × Part) → (Nat → Option Seen) × List UploadEvent
  | [] => (early, [])
  | (stream, part) :: parts =>
    if client.isArriving stream || (early stream).isSome then
      let left := seenWith (early stream) part
      let (last, more) := partEvents connection client
        (fun other => if other = stream then left else early other) parts
      (last, left.toList.map (.early ⟨connection, stream⟩) ++ more)
    else
      let (last, more) := partEvents connection client early parts
      (last, .stream (partEvent connection (stream, part)) :: more)

/-- What a frame of the server does, and what it adds to the history. The server may send what
`sendRaw` lets it send if the requests that are arriving were complete. A request that it begins to
answer is over. -/
noncomputable def Uploading.sendRaw (limits : Limits) (hpack : Compression) (connection : Conn)
    (uploading : Uploading hpack.Table) (raw : RawFrame) (octets : Bytes) :
    Uploading hpack.Table × List UploadEvent :=
  let reading := uploading.reading
  let client := reading.state.client
  let completed := client.completed limits
  let (next, parts) := H2.sendRaw hpack
    { reading with state := { reading.state with client := completed } } raw octets
  let (early, events) := partEvents connection client uploading.early parts
  let answered : ClientSide hpack.Table :=
    { client with
      requests := fun stream =>
        if stream ∈ parts.map (·.1) then completed.requests stream else client.requests stream }
  ({ reading := { next with state := { next.state with client := answered } }, early },
    events ++ if next.junk then [.stream (.whole (.junk ⟨connection, 0⟩))] else [])

/-- What frames of the server do, one after the other, until one that it may not send. -/
noncomputable def Uploading.sendFrames (limits : Limits) (hpack : Compression) (connection : Conn)
    (uploading : Uploading hpack.Table) :
    List (RawFrame × Bytes) → Uploading hpack.Table × List UploadEvent
  | [] => (uploading, [])
  | (raw, octets) :: frames =>
    if uploading.reading.junk then (uploading, [])
    else
      let (next, events) := uploading.sendRaw limits hpack connection raw octets
      let (last, more) := next.sendFrames limits hpack connection frames
      (last, events ++ more)

/-! ## The history -/

/-- What a network event of the connection `connection` does, and what it adds to the history. -/
noncomputable def Uploading.step (limits : Limits) (hpack : Compression) (connection : Conn)
    (uploading : Uploading hpack.Table) : NetEvent → Uploading hpack.Table × List UploadEvent
  | .recv _ octets =>
    ({ uploading with reading := (uploading.reading.receive limits hpack octets).1 },
      uploading.reading.receiveUploads limits hpack connection octets)
  | .send _ octets =>
    if uploading.reading.junk then (uploading, [])
    else
      let (frames, left) := rawFrames (uploading.reading.sent ++ octets)
      { uploading with reading := { uploading.reading with sent := left } }.sendFrames limits hpack
        connection frames
  | .accept _ | .close _ => (uploading, [])

/-- What the network events `own` of the connection `connection` do, and what they add to the
history. -/
noncomputable def Uploading.run (limits : Limits) (hpack : Compression) (connection : Conn)
    (uploading : Uploading hpack.Table) :
    (own : List NetEvent) → Uploading hpack.Table × List UploadEvent
  | [] => (uploading, [])
  | e :: own =>
    let (next, events) := uploading.step limits hpack connection e
    let (last, more) := next.run limits hpack connection own
    (last, events ++ more)

end Wandler.H2
