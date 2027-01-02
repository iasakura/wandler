/-
The history with the requests that are arriving.

`streamOf` (`Wandler/Http/Stream.lean`) has a request when its last byte has arrived. A server that
calls the handler earlier, when the head has arrived, does two things that it does not show. It
reads a body while it arrives. And it may answer a request of which only a part has arrived: with a
403, say, when the head already says that the client may not send this. `streamOf` reads such an
answer as `junk`, bytes that the server may not send.

`uploadsOf` is the history of such a server. It has the events of `streamOf`, with the same
meaning, and two more:

* `arriving i r`: bytes of the request `i` arrived, and it is not complete. `r` is what has arrived
  of it so far: its head, and in `r.body` the beginning of its body.
* `early i left`: a part of the response to `i` left, and the request is not complete. `left` is
  what has left of the response so far.

If a server never answers early, `uploadsOf` without its `arriving` events is `streamOf`
(`streamIn_uploadsOf` in `Wandler/Http/UploadsFacts.lean`).

This is for HTTP/1.1. The server does not have to read the rest of a request that it has answered
early: it may close the connection.
-/
module

public import Wandler.Http.Stream

@[expose] public section

namespace Wandler

inductive UploadEvent where
  /-- An event of the history with the parts of responses (`streamOf`). -/
  | stream (event : StreamEvent)
  /-- Bytes of the request `i` arrived, and it is not complete. `r` is what has arrived so far:
  its head, and in `r.body` the beginning of its body. -/
  | arriving (i : ReqId) (r : Request)
  /-- A part of the response to `i` left, and the request is not complete. `left` is what has left
  of the response so far. If `left.ended`, the response is complete. -/
  | early (i : ReqId) (left : Seen)
deriving Repr, DecidableEq

/-- The history with the parts of responses in a history with arriving requests. It has the
requests that are complete, and what has left of the responses to these. -/
def streamIn (uploads : List UploadEvent) : List StreamEvent :=
  uploads.filterMap fun
    | .stream event => some event
    | _ => none

/-- What has arrived of the request `i`, when bytes of it arrived the last time and it was not
complete. -/
def arrivedIn (uploads : List UploadEvent) (i : ReqId) : Option Request :=
  uploads.reverse.findSome? fun
    | .arriving j r => if j = i then some r else none
    | _ => none

/-! ## Reading a request that is arriving (HTTP/1.1) -/

/-- `arrivedChunks` with a bound on the number of chunks, to recur on. `before` is the data of the
chunks before `bs`. -/
def arrivedChunksFuel : Nat → (before : Bytes) → (bs : Bytes) → Bytes
  | 0, before, _ => before
  | fuel + 1, before, bs =>
    match cutCrlf bs with
    | none => before
    | some (line, rest) =>
      match readChunkSize line with
      | none => before
      | some size =>
        if size = 0 ∨ rest.length < size + 2 then before ++ rest.take size
        else arrivedChunksFuel fuel (before ++ rest.take size) (rest.drop (size + 2))

/-- The data at the start of a chunked body of which `bs` has arrived, also that of a chunk that is
not complete. It is used for a body that `readChunks` does not refuse, so it checks nothing. -/
def arrivedChunks (bs : Bytes) : Bytes := arrivedChunksFuel (bs.length + 1) [] bs

/-- What has arrived of the content of a request's body that is delimited as `kind` says, where
`bs` is what follows the head. -/
def arrivedContent : (kind : BodyKind) → (bs : Bytes) → Bytes
  | .length n, bs => bs.take n
  | .chunked, bs => arrivedChunks bs

/-- What has arrived of the request at the start of `bs`, if the request is not complete but its
head is. -/
def arriving (limits : Limits) (bs : Bytes) : Option Request :=
  match parseRequest limits bs, splitHead bs with
  | .more, some (head, rest) =>
    (readRequestHead head).map fun (r, kind) => { r with body := arrivedContent kind rest }
  | _, _ => none

/-- What follows the complete messages at the start of `bs`. -/
def afterMessages (limits : Limits) (bs : Bytes) : Bytes :=
  match h : parseRequest limits bs with
  | .done _ rest => afterMessages limits rest
  | _ => bs
termination_by bs.length
decreasing_by exact parseRequest_stable.lt h

/-- The request that is arriving on `c`, if there is one whose head has arrived. Its number is that
of the messages before it. -/
def arrivingOn (limits : Limits) (c : Conn) (h : List NetEvent) : Option (ReqId × Request) :=
  (arriving limits (afterMessages limits (received c h))).map fun r =>
    (⟨c, (requestsOn limits c h).length⟩, r)

/-! ## Reading the responses -/

/-- What the server may send after it has received `bs`, if it may answer a request as soon as the
head has arrived. This is `turns`, but the last request may be one that is not complete. -/
def earlyTurns (limits : Limits) (bs : Bytes) : List Turn :=
  match h : parseRequest limits bs with
  | .more =>
    match arriving limits bs with
    | some r => [.answer (questionOf (.ok r)) (expectsContinue limits bs)]
    | none => []
  | .bad why => [.answer (questionOf (.error why)) (expectsContinue limits bs)]
  | .done r rest => .answer (questionOf (.ok r)) (expectsContinue limits bs) :: earlyTurns limits rest
termination_by bs.length
decreasing_by exact parseRequest_stable.lt h

/-- The responses sent on `c`, in order, as in `responsesOn`. The last may be to a request that is
not complete. -/
def answersOn (limits : Limits) (c : Conn) (h : List NetEvent) : List (Option Response) :=
  responses (earlyTurns limits (received c h)) (sent c h)

/-- What has been read of these responses, as in `seenOn`. -/
def seenAnswersOn (limits : Limits) (c : Conn) (h : List NetEvent) : List Seen :=
  seenAll (earlyTurns limits (received c h)) (sent c h)

/-- The server has sent on `c` what it may not send, as in `SentJunk`. -/
def SentWrong (limits : Limits) (c : Conn) (h : List NetEvent) : Prop :=
  ∃ n ≤ h.length, none ∈ answersOn limits c (h.take n)

instance (limits : Limits) (c : Conn) (h : List NetEvent) : Decidable (SentWrong limits c h) := by
  unfold SentWrong; infer_instance

/-- The events of the responses on `c`, as what is read of them grows from `old` to `new`.
`complete` messages have arrived on `c`. The events of the responses to these are those of
`newParts`. One more response is early. -/
def newAnswers (c : Conn) (complete : Nat) (old new : List Seen) : List UploadEvent :=
  (newParts c old (new.take complete)).map .stream ++
    match new[complete]? with
    | some left => if old[complete]? = some left then [] else [.early ⟨c, complete⟩ left]
    | none => []

/-- The events of the network event `e` after the history `h`. What is received completes requests,
and then the next one may be arriving. What is sent has the parts of responses that it adds, and
then a `junk` if the server may not send it, as in `streamAt`. -/
def uploadsAt (limits : Limits) (h : List NetEvent) (e : NetEvent) : List UploadEvent :=
  match e with
  | .recv c _ =>
    (newEvents (inEvent c) (requestsOn limits c h) (requestsOn limits c (h ++ [e]))).map
        (fun event => .stream (.whole event)) ++
      (arrivingOn limits c (h ++ [e])).toList.map fun (i, r) => .arriving i r
  | .send c _ =>
    if SentWrong limits c h then []
    else newAnswers c (requestsOn limits c h).length (seenAnswersOn limits c h)
          (seenAnswersOn limits c (h ++ [e])) ++
      ((newEvents (outEvent c) (answersOn limits c h) (answersOn limits c (h ++ [e]))).filter
        Event.isJunk).map fun event => .stream (.whole event)
  | .accept _ | .close _ => []

def uploadsFrom (limits : Limits) (past : List NetEvent) : List NetEvent → List UploadEvent
  | [] => []
  | e :: h => uploadsAt limits past e ++ uploadsFrom limits (past ++ [e]) h

/-- The history with arriving requests of a history of bytes, for a server with the limits
`limits`. -/
def uploadsOf (limits : Limits) (h : List NetEvent) : List UploadEvent := uploadsFrom limits [] h

end Wandler
