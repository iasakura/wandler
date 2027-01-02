/-
What a server of HTTP/2 sends of one answer.

A write of the server shows parts of a response to the client, or none: a HEADERS frame shows the
header section, a DATA frame shows content, and SETTINGS shows nothing. `Answers` says that the parts
of a write are the next ones of one answer, by what the server has sent on the stream before.
`leaves_start` says what this means for the history.
-/
module

public import Wandler.Http.MayLeave
public import Wandler.Http.VersionsStepsH2

@[expose] public section

namespace Wandler.H2

/-- An answer of the server to the message `message`, which arrived on the stream `stream`:
`response`, as far as the handler has given it. If `ended`, this is the whole response. -/
structure Answer where
  stream : Nat
  message : Except Refusal Request
  response : Response
  ended : Bool

/-- `parts` are the next parts of `answer` on the connection `connection`, of whose responses as much
has left as `responses` says. The server has heard of the message (`heard`), and its response is not
complete before. Without an answer, there are no parts. -/
def Answers (connection : Conn) (heard : List (Nat × Except Refusal Request))
    (responses : Nat → ResponseState) (parts : List (Nat × Part)) : Option Answer → Prop
  | none => parts = []
  | some answer =>
    (answer.stream, answer.message) ∈ heard ∧ responses answer.stream ≠ .ended ∧
      MayLeaveAfter connection answer.stream (responses answer.stream) answer.response parts ∧
      ((answer.stream, .ended answer.response) ∈ parts → answer.ended = true)

/-- The stream whose request the next step of the server goes on with: it reads content or a header
section. -/
def Step.fills : Step → Option Nat
  | .piece (.block stream _ _) _ | .piece (.frame (.data stream _ _ _)) _ => some stream
  | _ => none

/-- The stream that the next step of the server ends before its request is complete, or that it makes
useless: the client resets it, or makes an error on it. -/
def Step.cuts : Step → Option Nat
  | .piece (.frame (.rstStream stream _)) _ | .streamError stream _ _ => some stream
  | _ => none

/-- What the server has heard and still counts after the step. It answers nothing on a stream that the
step has cut. -/
def Step.still (step : Step) (heard : List (Nat × Except Refusal Request)) :
    List (Nat × Except Refusal Request) :=
  match step.cuts with
  | some stream => heard.filter fun message => message.1 ≠ stream
  | none => heard

theorem Step.still_sub (step : Step) (heard : List (Nat × Except Refusal Request)) :
    ∀ message ∈ step.still heard, message ∈ heard := by
  intro message mem
  unfold Step.still at mem
  split at mem
  · exact (List.mem_filter.1 mem).1
  · exact mem

theorem Step.still_of_none {step : Step} (none : step.cuts = none)
    (heard : List (Nat × Except Refusal Request)) : step.still heard = heard := by
  unfold Step.still; rw [none]

theorem Step.mem_still {step : Step} {stream : Nat} (cuts : step.cuts = some stream)
    {heard : List (Nat × Except Refusal Request)} {message : Nat × Except Refusal Request}
    (mem : message ∈ heard) (other : message.1 ≠ stream) : message ∈ step.still heard := by
  unfold Step.still; rw [cuts]
  exact List.mem_filter.2 ⟨mem, by simpa using other⟩

/-- The server may begin to answer the message on the stream `stream`: it has read all whole frames
that have arrived, or it refuses the message. `octets` have arrived after what it has read. This is
for a server that answers before the request is complete: then it knows whether the request is
complete. -/
def MayBegin (octets : Bytes) (heard : List (Nat × Except Refusal Request)) (stream : Nat) : Prop :=
  (rawFrames octets).1 = [] ∨ ∃ why, (stream, .error why) ∈ heard

/-- If the response of `answer` begins, it may (`MayBegin`). -/
def Late (octets : Bytes) (heard : List (Nat × Except Refusal Request))
    (responses : Nat → ResponseState) (answer : Option Answer) : Prop :=
  ∀ one, answer = some one → responses one.stream = .none → MayBegin octets heard one.stream

variable {limits : Limits} {hpack : Compression}

/-- At the start of a write, all events that it adds may leave next of the answer. `own` are the
network events of the connection, `now` is what they say of it, and the server has read up to
`seen`. -/
theorem leaves_start {connection : Conn} {own : List NetEvent} {seen : Reading hpack.Table}
    {octets out : Bytes} {heard waiting : List (Nat × Except Refusal Request)}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (single : ∀ e ∈ own, e.carries connection = true) (wf : Wf (historyOf limits hpack own))
    (version : versionOf (received connection own) = .http2)
    (behind : Behind limits hpack (readingsAfter limits hpack own connection) seen octets)
    (mem : ∀ request ∈ heard ++ waiting,
      arrivedEvent connection request ∈ h2Of limits hpack own)
    (unique : hpack.Unique) (maySend : MaySendAll hpack seen.state out server parts)
    {answer : Option Answer}
    (answers : Answers connection heard seen.state.server.responses parts answer) :
    match answer with
    | none =>
      (readingsAfter limits hpack own connection).sendParts hpack connection out = []
    | some answer =>
      MayLeave (streamAllOf limits hpack own) ⟨connection, answer.stream⟩ answer.response
          ((readingsAfter limits hpack own connection).sendParts hpack connection out) ∧
        inEvent connection answer.stream answer.message ∈ historyOf limits hpack own ∧
        Allowed (historyOf limits hpack own)
          (.resp ⟨connection, answer.stream⟩ answer.response) ∧
        (.whole (.resp ⟨connection, answer.stream⟩ answer.response) ∈
            (readingsAfter limits hpack own connection).sendParts hpack connection out →
          answer.ended = true ∧ (answer.stream, .ended answer.response) ∈ parts) := by
  rw [behind.sendParts unique maySend]
  cases answer with
  | none =>
    have none : parts = [] := answers
    subst none
    rfl
  | some answer =>
    obtain ⟨isHeard, notEnded, leave, last⟩ := answers
    have notEarly := not_sentEarly_of_wf (limits := limits) (hpack := hpack) (c := connection) wf
    have isH2 : historyOf limits hpack own = h2Of limits hpack own := by
      rw [historyOf_single own single notEarly, version]
    have same : (readingsAfter limits hpack own connection).state.server = seen.state.server := by
      obtain ⟨received, isNow, -⟩ := behind.reads
      rw [isNow]
      exact (Reading.readAll_same seen octets).server
    have shows := tracksParts_streamAllOf (limits := limits) (hpack := hpack) own single notEarly
      (by rw [version]; decide) answer.stream
    rw [same] at shows
    have arrived : inEvent connection answer.stream answer.message ∈ historyOf limits hpack own := by
      have isMem := mem _ (List.mem_append_left _ isHeard)
      rw [isH2]
      cases isMessage : answer.message <;> rw [isMessage] at isMem <;> exact isMem
    refine ⟨leave _ shows, arrived, ⟨?_, fun responded => ?_⟩, fun isMem => ?_⟩
    · cases isMessage : answer.message with
      | ok r => exact .inl ⟨r, by rw [isMessage] at arrived; exact arrived⟩
      | error why => exact .inr ⟨why, by rw [isMessage] at arrived; exact arrived⟩
    · rw [isH2] at responded
      have ended := ((tracks_h2Of own connection).responded answer.stream).1 responded
      rw [same] at ended
      exact notEnded ended
    · have ended : (answer.stream, Part.ended answer.response) ∈ parts := by
        obtain ⟨⟨stream, part⟩, isPart, isEvent⟩ := List.mem_map.1 isMem
        cases part with
        | head status fields => cases isEvent
        | data content => cases isEvent
        | ended response => cases isEvent; exact isPart
      exact ⟨last ended, ended⟩

end Wandler.H2
