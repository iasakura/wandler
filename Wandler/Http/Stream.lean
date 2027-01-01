/-
The history with the parts of responses: what clients have of a response before it is complete.

In `httpOf`, a response happens when its last byte is sent. A client has most of a response long
before that, and it has a part of it for good if the connection is lost on the way. `streamOf`
reads the same bytes as `httpOf`, and also says when the head of a response has left and when bytes
of its content have left:

* `StreamEvent` is an event of `httpOf` (`whole`), or a part of a response: `head`, `data`.
* `streamOf : Limits → List NetEvent → List StreamEvent` is the history with parts. It is a function
  of the bytes, as `httpOf` is. Content is counted as it leaves: a `data` happens with every piece
  that the network sends and that has bytes of content, however the server or the network cuts the
  response.
* Without the parts it is `httpOf` (`wholeOf_streamOf`), and a complete response is its head and the
  content that left before it (`parts_agree`). Both are in `Wandler/Http/StreamFacts.lean`.

The head of a response is read when its last byte has left, so the bytes of a head that is not
complete are in no event.

The parts do not depend on how the version of HTTP delimits a body. `arrivedBody` is the one
definition here that does: it says how much of a body has arrived.
-/
module

public import Wandler.Http.History

@[expose] public section

namespace Wandler

/-! ## Parts of a response -/

/-- What is sent first of a response: the status and the header fields that the handler added. -/
structure ResponseHead where
  status : Nat
  fields : List Field := []
deriving Repr, DecidableEq

def Response.head (response : Response) : ResponseHead :=
  { status := response.status, fields := response.fields }

inductive StreamEvent where
  /-- An event of the history of whole messages (`httpOf`): a request arrived, a response is
  complete. -/
  | whole (event : Event)
  /-- The head of the response to `requestId` has left. -/
  | head (requestId : ReqId) (head : ResponseHead)
  /-- These bytes of the content of the response to `requestId` have left. -/
  | data (requestId : ReqId) (content : Bytes)
deriving Repr, DecidableEq

/-- The history of whole messages in a history with parts. -/
def wholeOf (stream : List StreamEvent) : List Event :=
  stream.filterMap fun
    | .whole event => some event
    | _ => none

/-- The head of the response to `requestId`, if it has left. -/
def headOf (stream : List StreamEvent) (requestId : ReqId) : Option ResponseHead :=
  stream.findSome? fun
    | .head otherId head => if otherId = requestId then some head else none
    | _ => none

/-- The content of the response to `requestId` that has left: what a client has of its body. -/
def shownOf (stream : List StreamEvent) (requestId : ReqId) : Bytes :=
  stream.flatMap fun
    | .data otherId content => if otherId = requestId then content else []
    | _ => []

/-! ## Reading the parts off the bytes (HTTP/1.1) -/

/-- What has been read of one response. -/
structure Seen where
  head : ResponseHead
  /-- The content that has arrived. -/
  content : Bytes
  /-- The response is complete. -/
  ended : Bool
deriving Repr, DecidableEq

/-- A complete response, as what has been read of it. -/
def Seen.complete (response : Response) : Seen :=
  { head := response.head, content := response.body, ended := true }

/-- What has been read, as a response. -/
def Seen.response (seen : Seen) : Response :=
  { status := seen.head.status, fields := seen.head.fields, body := seen.content }

/-- How much has arrived of the content of a body that is delimited as `kind` says, where `bytes`
are the bytes after the head. -/
def arrivedBody : (kind : BodyKind) → (bytes : Bytes) → Bytes
  | .length n, bytes => bytes.take n
  | .chunked, bytes => (readParts bytes).1

/-- What can be read of a response that is not complete, to a request with `question`: nothing
before its head is whole, then its head and the content that has arrived. -/
def seenOf (question : Question) (bytes : Bytes) : Option Seen :=
  match splitHead bytes with
  | none => none
  | some (headBytes, rest) =>
    (readResponseHead question headBytes).map fun (response, kind) =>
      { head := response.head, content := arrivedBody kind rest, ended := false }

/-- `bytes` without the `continueResponse` that `parseAnswer` skips: one that comes first, if
`expects`. What is left is the response, or the start of it. -/
def afterContinue (expects : Bool) (bytes : Bytes) : Bytes :=
  if expects ∧ continueResponse <+: bytes then bytes.drop continueResponse.length else bytes

/-- What can be read of the responses at the start of `bytes`, where `turns` say what the server may
send, as in `responses`: the complete ones, then the one that is being sent. Nothing is read of
bytes that are not a response. -/
def seenAll : List Turn → Bytes → List Seen
  | .answer question expects :: turns, bytes =>
    match parseAnswer question expects bytes with
    | .done response rest => .complete response :: seenAll turns rest
    | .bad _ => []
    | .more => (seenOf question (afterContinue expects bytes)).toList
  | .waits :: _, _ | [], _ => []

/-- What has been read of the responses sent on `c`. -/
def seenOn (limits : Limits) (c : Conn) (history : List NetEvent) : List Seen :=
  seenAll (turns limits (received c history)) (sent c history)

/-- The events of one response, as what is read of it grows from `old` to `new`: its head if it
was not read before, the content that is new, and the response if it is now complete. -/
def partsOf (requestId : ReqId) (old : Option Seen) (new : Seen) : List StreamEvent :=
  let shownBefore : Bytes := (old.map Seen.content).getD []
  let endedBefore : Bool := (old.map Seen.ended).getD false
  (if old.isNone then [.head requestId new.head] else []) ++
  (if shownBefore.length < new.content.length then
    [.data requestId (new.content.drop shownBefore.length)] else []) ++
  (if new.ended && !endedBefore then [.whole (.resp requestId new.response)] else [])

/-- The events of the responses on `c`, as what is read of them grows from `old` to `new`. The
`position`-th response answers the `position`-th request, as in `httpOf`. -/
def newParts (c : Conn) (old new : List Seen) : List StreamEvent :=
  (new.mapIdx fun (position : Nat) (seen : Seen) =>
    partsOf ⟨c, position⟩ old[position]? seen).flatten

def Event.isJunk : Event → Bool
  | .junk _ => true
  | _ => false

/-- The events of the network event `e` after the history `history`. What is received has no
parts. What is sent has the parts that it adds, and then the `junk` of `httpOf`, if it is one. As
in `httpOf`, nothing is read of what the server sends on a connection after a `junk`. -/
def streamAt (limits : Limits) (history : List NetEvent) (e : NetEvent) : List StreamEvent :=
  match e with
  | .send c _ =>
    if SentJunk limits c history then []
    else newParts c (seenOn limits c history) (seenOn limits c (history ++ [e])) ++
      ((eventsAt limits history e).filter Event.isJunk).map .whole
  | _ => (eventsAt limits history e).map .whole

def streamFrom (limits : Limits) (past : List NetEvent) : List NetEvent → List StreamEvent
  | [] => []
  | e :: history => streamAt limits past e ++ streamFrom limits (past ++ [e]) history

/-- The history with parts of a history of bytes, for a server with the limits `limits`. -/
def streamOf (limits : Limits) (history : List NetEvent) : List StreamEvent :=
  streamFrom limits [] history

/-! ## The order of the parts (HTTP/1.1)

A part belongs to a response that is not complete, and in HTTP/1.1 only one response of a
connection is being sent. Like `InOrder`, this is about how the bytes are read: it holds of
`streamOf limits history` for any bytes (`partsInOrder_streamOf`). -/

/-- A part is in its place. A head is that of the next response of its connection to be complete,
to a request that has arrived, and it is the first. Content comes after the head of the same
response, before the response is complete. -/
def PartInPlace (stream : List StreamEvent) : StreamEvent → Prop
  | .whole _ => True
  | .head requestId _ =>
    InTurn (wholeOf stream) requestId ∧ Arrived (wholeOf stream) requestId ∧
      headOf stream requestId = none
  | .data requestId _ => InTurn (wholeOf stream) requestId ∧ (headOf stream requestId).isSome

def PartsInOrderFrom (past : List StreamEvent) : List StreamEvent → Prop
  | [] => True
  | event :: stream => PartInPlace past event ∧ PartsInOrderFrom (past ++ [event]) stream

/-- Every part was in its place when it happened. -/
def PartsInOrder (stream : List StreamEvent) : Prop := PartsInOrderFrom [] stream

end Wandler
