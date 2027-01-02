/-
`uploadsAllOf` as a program, to compute examples.

With HPACK, `uploadsAllRun limits` is the function `uploadsAllOf limits H2.hpack`
(`uploadsAllRun_eq`). The programs are those of `Wandler/Http/Uploads.lean` for connections of
HTTP/1.1, and for HTTP/2 what `Wandler/Http/H2/Uploads.lean` defines, with the programs of
`Wandler/Http/H2/Run.lean`.
-/
module

public import Wandler.Http.H2.UploadsFacts
public import Wandler.Http.VersionsStreamRun
public import Wandler.Http.VersionsUploads

@[expose] public section

namespace Wandler.H2.Run

/-- `beginning`, as a program. -/
def beginning (limits : Limits) (fields : List Field) (content : Bytes) : Option Request :=
  match readRequest limits fields (List.replicate (saidLength fields) 0) with
  | .ok whole => some { whole with body := content }
  | .error _ => none

/-- `arrivingEvents`, as a program. -/
def arrivingEvents (limits : Limits) (connection : Conn) (stream : Nat)
    (before after : ClientSide hpack.Table) : List UploadEvent :=
  if after.requests stream = before.requests stream then []
  else
    match after.requests stream with
    | some (.started fields content) =>
      (beginning limits fields content).toList.map (.arriving ⟨connection, stream⟩)
    | _ => []

/-- `framesUploads`, as a program. -/
def framesUploads (limits : Limits) (connection : Conn) (reading : Reading hpack.Table) :
    List (RawFrame × Bytes) → List UploadEvent
  | [] => []
  | (raw, _) :: frames =>
    if reading.failed then []
    else
      let (next, arrived) := receiveRaw limits reading raw
      arrived.toList.map (fun message => .stream (.whole (arrivedEvent connection message))) ++
        arrivingEvents limits connection raw.stream reading.state.client next.state.client ++
        framesUploads limits connection next frames

/-- `Reading.receiveUploads`, as a program. -/
def receiveUploads (limits : Limits) (connection : Conn) (reading : Reading hpack.Table)
    (octets : Bytes) : List UploadEvent :=
  if reading.failed then []
  else
    let arrived : Reading hpack.Table :=
      { reading with received := reading.received ++ octets }.afterPreface
    if arrived.failed || !arrived.prefaced then []
    else
      let (frames, left) := rawFrames arrived.received
      framesUploads limits connection { arrived with received := left } frames

/-- `ClientSide.completed`, as a program. -/
def completed (limits : Limits) (client : ClientSide hpack.Table) : ClientSide hpack.Table :=
  { client with
    requests := fun stream =>
      match client.requests stream with
      | some (.started fields content) =>
        match beginning limits fields content with
        | some r => some (.ended r.method)
        | none => some (.started fields content)
      | other => other }

/-- `Uploading.sendRaw`, as a program. -/
def sendUploadsRaw (limits : Limits) (connection : Conn) (uploading : Uploading hpack.Table)
    (raw : RawFrame) (octets : Bytes) : Uploading hpack.Table × List UploadEvent :=
  let reading := uploading.reading
  let client := reading.state.client
  let completed := completed limits client
  let (next, parts) :=
    sendRaw { reading with state := { reading.state with client := completed } } raw octets
  let (early, events) := partEvents connection client uploading.early parts
  let answered : ClientSide hpack.Table :=
    { client with
      requests := fun stream =>
        if stream ∈ parts.map (·.1) then completed.requests stream else client.requests stream }
  ({ reading := { next with state := { next.state with client := answered } }, early },
    events ++ if next.junk then [.stream (.whole (.junk ⟨connection, 0⟩))] else [])

/-- `Uploading.sendFrames`, as a program. -/
def sendUploadsFrames (limits : Limits) (connection : Conn) (uploading : Uploading hpack.Table) :
    List (RawFrame × Bytes) → Uploading hpack.Table × List UploadEvent
  | [] => (uploading, [])
  | (raw, octets) :: frames =>
    if uploading.reading.junk then (uploading, [])
    else
      let (next, events) := sendUploadsRaw limits connection uploading raw octets
      let (last, more) := sendUploadsFrames limits connection next frames
      (last, events ++ more)

/-- `Uploading.step`, as a program. -/
def stepUploads (limits : Limits) (connection : Conn) (uploading : Uploading hpack.Table) :
    NetEvent → Uploading hpack.Table × List UploadEvent
  | .recv _ octets =>
    ({ uploading with reading := (receiveOctets limits uploading.reading octets).1 },
      receiveUploads limits connection uploading.reading octets)
  | .send _ octets =>
    if uploading.reading.junk then (uploading, [])
    else
      let (frames, left) := rawFrames (uploading.reading.sent ++ octets)
      sendUploadsFrames limits connection
        { uploading with reading := { uploading.reading with sent := left } } frames
  | .accept _ | .close _ => (uploading, [])

/-- `Uploading.run`, as a program. -/
def runUploads (limits : Limits) (connection : Conn) (uploading : Uploading hpack.Table) :
    List NetEvent → Uploading hpack.Table × List UploadEvent
  | [] => (uploading, [])
  | e :: own =>
    let (next, events) := stepUploads limits connection uploading e
    let (last, more) := runUploads limits connection next own
    (last, events ++ more)

theorem beginning_eq (limits : Limits) (fields : List Field) (content : Bytes) :
    beginning limits fields content = H2.beginning limits fields content :=
  (beginning_eq_readRequest limits fields content).symm

theorem arrivingEvents_eq (limits : Limits) (connection : Conn) (stream : Nat)
    (before after : ClientSide hpack.Table) :
    arrivingEvents limits connection stream before after =
      H2.arrivingEvents limits connection stream before after := by
  unfold arrivingEvents H2.arrivingEvents
  simp only [beginning_eq]
  rfl

theorem framesUploads_eq (limits : Limits) (connection : Conn) (frames : List (RawFrame × Bytes)) :
    ∀ reading : Reading hpack.Table,
      framesUploads limits connection reading frames =
        H2.framesUploads limits hpack connection reading frames := by
  induction frames with
  | nil => exact fun _ => rfl
  | cons frame frames ih =>
    intro reading
    obtain ⟨raw, octets⟩ := frame
    unfold framesUploads H2.framesUploads
    simp only [receiveRaw_eq, arrivingEvents_eq, ih]

theorem receiveUploads_eq (limits : Limits) (connection : Conn) (reading : Reading hpack.Table)
    (octets : Bytes) :
    receiveUploads limits connection reading octets =
      reading.receiveUploads limits hpack connection octets := by
  unfold receiveUploads Reading.receiveUploads
  simp only [framesUploads_eq]

theorem completed_eq (limits : Limits) (client : ClientSide hpack.Table) :
    completed limits client = client.completed limits := by
  unfold completed ClientSide.completed
  simp only [beginning_eq]
  rfl

theorem sendUploadsRaw_eq (limits : Limits) (connection : Conn)
    (uploading : Uploading hpack.Table) (raw : RawFrame) (octets : Bytes) :
    sendUploadsRaw limits connection uploading raw octets =
      uploading.sendRaw limits hpack connection raw octets := by
  unfold sendUploadsRaw Uploading.sendRaw
  simp only [sendRaw_eq, completed_eq]

theorem sendUploadsFrames_eq (limits : Limits) (connection : Conn)
    (frames : List (RawFrame × Bytes)) :
    ∀ uploading : Uploading hpack.Table,
      sendUploadsFrames limits connection uploading frames =
        uploading.sendFrames limits hpack connection frames := by
  induction frames with
  | nil => exact fun _ => rfl
  | cons frame frames ih =>
    intro uploading
    obtain ⟨raw, octets⟩ := frame
    unfold sendUploadsFrames Uploading.sendFrames
    simp only [sendUploadsRaw_eq, ih]

theorem stepUploads_eq (limits : Limits) (connection : Conn) (uploading : Uploading hpack.Table)
    (e : NetEvent) :
    stepUploads limits connection uploading e = uploading.step limits hpack connection e := by
  cases e with
  | recv c octets =>
    unfold stepUploads Uploading.step
    simp only [receiveOctets_eq, receiveUploads_eq]
  | send c octets =>
    unfold stepUploads Uploading.step
    simp only [sendUploadsFrames_eq]
  | _ => rfl

theorem runUploads_eq (limits : Limits) (connection : Conn) (own : List NetEvent) :
    ∀ uploading : Uploading hpack.Table,
      runUploads limits connection uploading own = uploading.run limits hpack connection own := by
  induction own with
  | nil => exact fun _ => rfl
  | cons e own ih =>
    intro uploading
    unfold runUploads Uploading.run
    simp only [stepUploads_eq, ih]

end Wandler.H2.Run

namespace Wandler

/-- `versionUploadsAt limits H2.hpack`, as a program. -/
def versionUploadsRun (limits : Limits) (own : List NetEvent) (e : NetEvent) : List UploadEvent :=
  match versionOf (received e.conn own), versionOf (received e.conn (own ++ [e])) with
  | .http1, _ => uploadsAt limits own e
  | .http2, _ =>
    (H2.Run.stepUploads limits e.conn
      (H2.Run.runUploads limits e.conn (.initial H2.hpack) own).1 e).2
  | .undecided, .http1 => uploadsOf limits (own ++ [e])
  | .undecided, .http2 => (H2.Run.runUploads limits e.conn (.initial H2.hpack) (own ++ [e])).2
  | .undecided, .undecided =>
    match e with
    | .send c _ => [.stream (.whole (.junk ⟨c, 0⟩))]
    | _ => []

def uploadsAllRunFrom (limits : Limits) (past : List NetEvent) : List NetEvent → List UploadEvent
  | [] => []
  | e :: h =>
    versionUploadsRun limits (octetsOn e.conn past) e ++ uploadsAllRunFrom limits (past ++ [e]) h

/-- The history with arriving requests of a history of octets, for a server with the limits `limits`
whose connections speak HTTP/1.1 or HTTP/2 with HPACK: `uploadsAllOf limits H2.hpack`, as a
program. -/
def uploadsAllRun (limits : Limits) (h : List NetEvent) : List UploadEvent :=
  uploadsAllRunFrom limits [] h

theorem versionUploadsRun_eq (limits : Limits) (own : List NetEvent) (e : NetEvent) :
    versionUploadsRun limits own e = versionUploadsAt limits H2.hpack own e := by
  unfold versionUploadsRun versionUploadsAt
  simp only [H2.Run.runUploads_eq, H2.Run.stepUploads_eq]
  cases versionOf (received e.conn own) <;>
    cases versionOf (received e.conn (own ++ [e])) <;> cases e <;> rfl

theorem uploadsAllRunFrom_eq (limits : Limits) (h : List NetEvent) :
    ∀ past, uploadsAllRunFrom limits past h = uploadsAllFrom limits H2.hpack past h := by
  induction h with
  | nil => exact fun _ => rfl
  | cons e h ih =>
    intro past
    simp only [uploadsAllRunFrom, uploadsAllFrom, versionUploadsRun_eq, ih]

/-- The program computes the history with arriving requests of a server that speaks HTTP/1.1 and
HTTP/2 with HPACK. -/
theorem uploadsAllRun_eq (limits : Limits) (h : List NetEvent) :
    uploadsAllRun limits h = uploadsAllOf limits H2.hpack h :=
  uploadsAllRunFrom_eq limits h []

end Wandler
