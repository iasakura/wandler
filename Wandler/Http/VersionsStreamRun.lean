/-
The history with the parts of responses of a server whose connections speak HTTP/1.1 or HTTP/2, as
a program: `streamAllOf` (`Wandler/Http/VersionsStream.lean`) for HPACK, as `historyRun` is
`historyOf`. `streamAllRun_eq` says that it is the same function. So the history with parts can be
run on octets.
-/
module

public import Wandler.Http.VersionsStreamFacts
public import Wandler.Http.VersionsRun

@[expose] public section

namespace Wandler.H2.Run

/-- `H2.framesParts hpack`, as a program. -/
def framesParts (connection : Conn) (reading : Reading hpack.Table) :
    List (RawFrame × Bytes) → List StreamEvent
  | [] => []
  | (raw, octets) :: frames =>
    if reading.junk then []
    else
      let (next, parts) := sendRaw reading raw octets
      sentParts connection next.junk parts ++ framesParts connection next frames

/-- `Reading.sendParts hpack`, as a program. -/
def sendParts (connection : Conn) (reading : Reading hpack.Table) (octets : Bytes) :
    List StreamEvent :=
  if reading.junk then []
  else
    let (frames, left) := rawFrames (reading.sent ++ octets)
    framesParts connection { reading with sent := left } frames

/-- The reading of the connection `connection` after the network events `own`, if all of them are on
this connection, as a program. -/
def readingAfter (limits : Limits) (connection : Conn) (reading : Reading hpack.Table) :
    List NetEvent → Reading hpack.Table
  | [] => reading
  | .recv c octets :: own =>
    readingAfter limits connection
      (if connection = c then (receiveOctets limits reading octets).1 else reading) own
  | .send c octets :: own =>
    readingAfter limits connection
      (if connection = c then (sendOctets c reading octets).1 else reading) own
  | .accept _ :: own => readingAfter limits connection reading own
  | .close _ :: own => readingAfter limits connection reading own

theorem framesParts_eq (connection : Conn) (frames : List (RawFrame × Bytes)) :
    ∀ reading : Reading hpack.Table,
      framesParts connection reading frames = H2.framesParts hpack connection reading frames := by
  induction frames with
  | nil => exact fun _ => rfl
  | cons frame frames ih =>
    intro reading
    obtain ⟨raw, octets⟩ := frame
    unfold framesParts H2.framesParts
    rw [sendRaw_eq]
    dsimp only
    rw [ih]

theorem sendParts_eq (connection : Conn) (reading : Reading hpack.Table) (octets : Bytes) :
    sendParts connection reading octets = reading.sendParts hpack connection octets := by
  unfold sendParts Reading.sendParts
  dsimp only
  rw [framesParts_eq]

theorem readingAfter_eq (limits : Limits) (connection : Conn) (own : List NetEvent) :
    ∀ readings : Conn → Reading hpack.Table,
      readingAfter limits connection (readings connection) own =
        readingsFrom limits hpack readings own connection := by
  induction own with
  | nil => exact fun _ => rfl
  | cons event own ih =>
    intro readings
    cases event with
    | accept c => exact ih readings
    | close c => exact ih readings
    | recv c octets =>
      rw [readingsFrom, ← ih, readingAfter, receiveOctets_eq]
      by_cases same : connection = c
      · subst same; simp only [↓reduceIte]
      · simp only [same, ↓reduceIte]
    | send c octets =>
      rw [readingsFrom, ← ih, readingAfter, sendOctets_eq]
      by_cases same : connection = c
      · subst same; simp only [↓reduceIte]
      · simp only [same, ↓reduceIte]

end Wandler.H2.Run

namespace Wandler

/-- `versionStreamAt limits H2.hpack`, as a program. -/
def versionStreamRun (limits : Limits) (own : List NetEvent) (e : NetEvent) : List StreamEvent :=
  match versionOf (received e.conn own), e with
  | .http1, _ => streamAt limits own e
  | .http2, .send c octets =>
    H2.Run.sendParts c (H2.Run.readingAfter limits c (H2.Reading.initial H2.hpack) own) octets
  | _, _ => (versionEventsRun limits own e).map .whole

def streamAllRunFrom (limits : Limits) (past : List NetEvent) : List NetEvent → List StreamEvent
  | [] => []
  | e :: h =>
    versionStreamRun limits (octetsOn e.conn past) e ++ streamAllRunFrom limits (past ++ [e]) h

/-- The history with parts of a history of octets, for a server with the limits `limits` whose
connections speak HTTP/1.1 or HTTP/2 with HPACK: `streamAllOf limits H2.hpack`, as a program. -/
def streamAllRun (limits : Limits) (h : List NetEvent) : List StreamEvent :=
  streamAllRunFrom limits [] h

theorem versionStreamRun_eq (limits : Limits) (own : List NetEvent) (e : NetEvent) :
    versionStreamRun limits own e = versionStreamAt limits H2.hpack own e := by
  unfold versionStreamRun versionStreamAt
  simp only [versionEventsRun_eq]
  cases versionOf (received e.conn own) <;> cases e <;> try rfl
  case http2.send c octets =>
    dsimp only
    rw [H2.Run.sendParts_eq]
    exact congrArg (fun reading => H2.Reading.sendParts H2.hpack c reading octets)
      (H2.Run.readingAfter_eq limits c own fun _ => H2.Reading.initial H2.hpack)

theorem streamAllRunFrom_eq (limits : Limits) (h : List NetEvent) :
    ∀ past, streamAllRunFrom limits past h = streamAllFrom limits H2.hpack past h := by
  induction h with
  | nil => exact fun _ => rfl
  | cons e h ih =>
    intro past
    simp only [streamAllRunFrom, streamAllFrom, versionStreamRun_eq, ih]

/-- The program computes the history with parts of a server that speaks HTTP/1.1 and HTTP/2 with
HPACK. -/
theorem streamAllRun_eq (limits : Limits) (h : List NetEvent) :
    streamAllRun limits h = streamAllOf limits H2.hpack h :=
  streamAllRunFrom_eq limits h []

end Wandler
