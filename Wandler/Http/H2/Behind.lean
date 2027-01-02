/-
A server that is behind: octets of the client have arrived that it has not read yet.

`tcp.Read` returns octets, and the history has all the requests in them at once (`Reading.receive`).
The Go program reads them afterwards, one step after the other (`nextStep`), and sends frames in
between. `Behind` says how what the server knows of the connection and the octets that it has not
read go together with the history. These theorems say that it stays so

* when more octets arrive (`Behind.receive`),
* when the server reads the next frame (`Behind.step`), and
* when the server sends what it may send by what it has read (`Behind.send`).

`waiting` are the requests in the octets that the server has not read yet. Each of them has arrived,
by the history. When the server reads on, it gets to them in this order (`waiting_step`). When it
sends, they do not become more (`waiting_send`).
-/
module

public import Wandler.Http.H2.Block
public import Wandler.Http.H2.Stable

@[expose] public section

namespace Wandler.H2

variable {limits : Limits} {hpack : Compression}

/-! ## Octets that arrive, or leave, in several parts -/

/-- A frame that is there is there, whatever follows it. -/
theorem readRaw_append {octets rest : Bytes} {raw : RawFrame}
    (read : readRaw octets = some (raw, rest)) (more : Bytes) :
    readRaw (octets ++ more) = some (raw, rest ++ more) := by
  obtain ⟨frame, rfl, isRaw⟩ := isRawFrame_of_readRaw read
  rw [List.append_assoc]
  exact readRaw_of_isRawFrame isRaw (rest ++ more)

/-- The frames in octets that come in two parts: those in the first part, and then those in the
second part with what was left of the first. -/
theorem rawFrames_append (octets more : Bytes) :
    rawFrames (octets ++ more) =
      ((rawFrames octets).1 ++ (rawFrames ((rawFrames octets).2 ++ more)).1,
        (rawFrames ((rawFrames octets).2 ++ more)).2) := by
  induction n : octets.length using Nat.strongRecOn generalizing octets with
  | ind n ih =>
  cases read : readRaw octets with
  | none => simp [rawFrames_none read]
  | some found =>
    obtain ⟨raw, rest⟩ := found
    have shorter := readRaw_shorter read
    rw [rawFrames_some read, rawFrames_some (readRaw_append read more),
      ih rest.length (by omega) rest rfl]
    obtain ⟨frame, rfl, -⟩ := isRawFrame_of_readRaw read
    simp

theorem receiveFrames_failed {reading : Reading hpack.Table} (failed : reading.failed = true)
    (frames : List (RawFrame × Bytes)) :
    receiveFrames limits hpack reading frames = (reading, []) := by
  cases frames <;> simp [receiveFrames, failed]

theorem receiveFrames_append (reading : Reading hpack.Table)
    (first second : List (RawFrame × Bytes)) :
    receiveFrames limits hpack reading (first ++ second) =
      ((receiveFrames limits hpack (receiveFrames limits hpack reading first).1 second).1,
        (receiveFrames limits hpack reading first).2 ++
          (receiveFrames limits hpack (receiveFrames limits hpack reading first).1 second).2) := by
  induction first generalizing reading with
  | nil => rfl
  | cons frame first ih =>
    cases failed : reading.failed with
    | true => simp [receiveFrames_failed failed]
    | false =>
      obtain ⟨raw, octets⟩ := frame
      simp [receiveFrames, failed, ih, List.append_assoc]

theorem sendFrames_junk {connection : Conn} {reading : Reading hpack.Table}
    (junk : reading.junk = true) (frames : List (RawFrame × Bytes)) :
    sendFrames hpack connection reading frames = (reading, []) := by
  cases frames <;> simp [sendFrames, junk]

theorem sendFrames_append {connection : Conn} (reading : Reading hpack.Table)
    (first second : List (RawFrame × Bytes)) :
    sendFrames hpack connection reading (first ++ second) =
      ((sendFrames hpack connection (sendFrames hpack connection reading first).1 second).1,
        (sendFrames hpack connection reading first).2 ++
          (sendFrames hpack connection
            (sendFrames hpack connection reading first).1 second).2) := by
  induction first generalizing reading with
  | nil => rfl
  | cons frame first ih =>
    cases junk : reading.junk with
    | true => simp [sendFrames_junk junk]
    | false =>
      obtain ⟨raw, octets⟩ := frame
      simp [sendFrames, junk, ih, List.append_assoc]

/-- The octets after the last whole frame do not matter to what frames do. -/
theorem sendFrames_sent {connection : Conn} (reading : Reading hpack.Table) (sent : Bytes)
    (frames : List (RawFrame × Bytes)) :
    sendFrames hpack connection { reading with sent } frames =
      ({ (sendFrames hpack connection reading frames).1 with sent },
        (sendFrames hpack connection reading frames).2) := by
  induction frames generalizing reading with
  | nil => rfl
  | cons frame frames ih =>
    obtain ⟨raw, octets⟩ := frame
    have one := sendRaw_sent reading sent raw octets
    unfold sendFrames
    dsimp only
    split
    · rfl
    · rw [one]
      dsimp only
      rw [ih]

theorem receiveFrames_received (reading : Reading hpack.Table) (received : Bytes)
    (frames : List (RawFrame × Bytes)) :
    receiveFrames limits hpack { reading with received } frames =
      ({ (receiveFrames limits hpack reading frames).1 with received },
        (receiveFrames limits hpack reading frames).2) := by
  induction frames generalizing reading with
  | nil => rfl
  | cons frame frames ih =>
    obtain ⟨raw, octets⟩ := frame
    have one := receiveRaw_received (limits := limits) reading received raw
    unfold receiveFrames
    dsimp only
    split
    · rfl
    · rw [one]
      dsimp only
      rw [ih]

/-- What the server sends does what its frames do, and the octets after them are left. -/
theorem Reading.send_eq {connection : Conn} {reading : Reading hpack.Table}
    (clean : reading.junk = false) (octets : Bytes) :
    reading.send hpack connection octets =
      ({ (sendFrames hpack connection reading (rawFrames (reading.sent ++ octets)).1).1 with
          sent := (rawFrames (reading.sent ++ octets)).2 },
        (sendFrames hpack connection reading (rawFrames (reading.sent ++ octets)).1).2) := by
  unfold Reading.send
  rw [ite_eq_right (by simp [clean])]
  exact sendFrames_sent reading _ _

/-- No octets do nothing. -/
theorem Reading.send_nothing {connection : Conn} {reading : Reading hpack.Table}
    (whole : reading.sent = []) (clean : reading.junk = false) :
    reading.send hpack connection [] = (reading, []) := by
  obtain ⟨state, prefaced, received, receiving, failed, _, sending, _⟩ := reading
  cases whole
  cases clean
  rfl

/-- What the server sends in two parts does what it does in one, if it may send the first part. -/
theorem Reading.send_two {connection : Conn} {reading : Reading hpack.Table} (first second : Bytes)
    (clean : (reading.send hpack connection first).1.junk = false) :
    reading.send hpack connection (first ++ second) =
      (((reading.send hpack connection first).1.send hpack connection second).1,
        (reading.send hpack connection first).2 ++
          ((reading.send hpack connection first).1.send hpack connection second).2) := by
  cases junk : reading.junk with
  | true => simp [Reading.send, junk] at clean
  | false =>
    rw [Reading.send_eq clean, Reading.send_eq junk, Reading.send_eq junk, ← List.append_assoc,
      rawFrames_append]
    dsimp only
    rw [sendFrames_append,
      sendFrames_sent (sendFrames hpack connection reading (rawFrames (reading.sent ++ first)).1).1
        (rawFrames (reading.sent ++ first)).2]

/-- If the server may send two parts, it may send the first of them. -/
theorem Reading.send_first {connection : Conn} {reading : Reading hpack.Table} (first second : Bytes)
    (clean : (reading.send hpack connection (first ++ second)).1.junk = false) :
    (reading.send hpack connection first).1.junk = false := by
  cases before : reading.junk with
  | true => simp [Reading.send, before] at clean
  | false =>
    rw [Reading.send_eq before, ← List.append_assoc, rawFrames_append] at clean
    rw [Reading.send_eq before]
    dsimp only at clean ⊢
    rw [sendFrames_append] at clean
    cases junk : (sendFrames hpack connection reading
      (rawFrames (reading.sent ++ first)).1).1.junk with
    | false => rfl
    | true =>
      rw [sendFrames_junk junk] at clean
      exact absurd clean (by simp [junk])

/-- If the server may send what it sends, the history says so. -/
theorem not_junk_of_clean {connection : Conn} {reading : Reading hpack.Table} {octets : Bytes}
    (clean : (reading.send hpack connection octets).1.junk = false) (i : ReqId) :
    Event.junk i ∉ (reading.send hpack connection octets).2 := by
  have noResponse : ∀ (parts : List (Nat × Part)), Event.junk i ∉ responsesOf connection parts :=
    fun parts mem => by
      obtain ⟨_, _, same⟩ := responsesOf_events parts _ mem
      cases same
  have all : ∀ (frames : List (RawFrame × Bytes)) (reading : Reading hpack.Table),
      (sendFrames hpack connection reading frames).1.junk = false →
      Event.junk i ∉ (sendFrames hpack connection reading frames).2 := by
    intro frames
    induction frames with
    | nil => exact fun _ _ mem => by cases mem
    | cons frame frames ih =>
      intro reading clean mem
      obtain ⟨raw, octets⟩ := frame
      unfold sendFrames at clean mem
      split at mem
      · cases mem
      · next before =>
        rw [ite_eq_right before] at clean
        dsimp only at clean mem
        cases junk : (sendRaw hpack reading raw octets).1.junk with
        | true =>
          rw [sendFrames_junk junk] at clean
          exact absurd clean (by simp [junk])
        | false =>
          rcases List.mem_append.1 mem with first | rest
          · rw [junk] at first
            simp [sentEvent, noResponse] at first
          · exact ih _ clean rest
  cases junk : reading.junk with
  | true => simp [Reading.send, junk]
  | false =>
    rw [Reading.send_eq junk] at clean ⊢
    exact all _ _ clean

/-! ## What the octets of the client do not change -/

/-- What a frame of the client leaves as it was: what the server has sent. -/
structure Reading.SameServer (before after : Reading hpack.Table) : Prop where
  server : after.state.server = before.state.server
  prefaced : after.prefaced = before.prefaced
  sent : after.sent = before.sent
  sending : after.sending = before.sending
  junk : after.junk = before.junk

theorem Reading.SameServer.trans {first second third : Reading hpack.Table}
    (one : first.SameServer second) (two : second.SameServer third) : first.SameServer third :=
  ⟨two.server.trans one.server, two.prefaced.trans one.prefaced, two.sent.trans one.sent,
    two.sending.trans one.sending, two.junk.trans one.junk⟩

theorem Reading.streamError_same (reading : Reading hpack.Table) (stream : Nat) :
    reading.SameServer (reading.streamError stream) := by
  unfold Reading.streamError
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem receiveRaw_same (reading : Reading hpack.Table) (raw : RawFrame) :
    reading.SameServer (receiveRaw limits hpack reading raw).1 := by
  unfold receiveRaw
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | exact reading.streamError_same _

theorem receiveFrames_same (reading : Reading hpack.Table) (frames : List (RawFrame × Bytes)) :
    reading.SameServer (receiveFrames limits hpack reading frames).1 := by
  induction frames generalizing reading with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons frame frames ih =>
    unfold receiveFrames
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact (receiveRaw_same reading frame.1).trans (ih _)

/-- 5.4.2: an error of a stream lets the client's side grow, as `Receives.grows` says of a
piece. -/
theorem ClientSide.failStream_grows {Table : Type} (client : ClientSide Table) (stream : Nat) :
    client.Grows (client.failStream stream) := by
  unfold ClientSide.failStream
  split
  · next isStarted =>
    exact .setRequest (Nat.le_refl _) rfl
      (fun _ before isBefore => by rw [isStarted] at isBefore; cases isBefore; exact id)
      rfl rfl rfl rfl
  · exact .refl _

theorem Reading.streamError_grows (reading : Reading hpack.Table) (stream : Nat) :
    reading.state.client.Grows (reading.streamError stream).state.client := by
  unfold Reading.streamError
  split
  · exact .refl _
  · exact reading.state.client.failStream_grows stream

theorem receiveRaw_grows (reading : Reading hpack.Table) (raw : RawFrame) :
    reading.state.client.Grows (receiveRaw limits hpack reading raw).1.state.client := by
  unfold receiveRaw
  dsimp only
  split
  · split
    · exact .refl _
    · exact reading.streamError_grows _
  · split
    · exact .refl _
    · exact reading.streamError_grows _
    · split
      · exact .refl _
      · exact .refl _
      · next assembled =>
        split
        · exact .refl _
        · next received =>
          have receives := receive_receives limits reading.state (assemble_proper assembled)
          rw [received] at receives
          exact receives.grows

theorem receiveFrames_grows (reading : Reading hpack.Table) (frames : List (RawFrame × Bytes)) :
    reading.state.client.Grows (receiveFrames limits hpack reading frames).1.state.client := by
  induction frames generalizing reading with
  | nil => exact .refl _
  | cons frame frames ih =>
    unfold receiveFrames
    split
    · exact .refl _
    · exact (receiveRaw_grows reading frame.1).trans (ih _)

/-! ## The octets of the client, for another side of the server -/

/-- The reading, as if the server had sent something else. -/
def Reading.withServer (reading : Reading hpack.Table) (server : ServerSide hpack.Table) :
    Reading hpack.Table :=
  { reading with state := { reading.state with server } }

/-- A frame of the client does the same whatever the server has sent. The request that it completes
is the same, or none if the server ignores the stream now. -/
theorem receiveRaw_server (unique : hpack.Unique) (reading : Reading hpack.Table)
    (server : ServerSide hpack.Table)
    (ignores : ∀ stream, reading.state.server.Ignores stream → server.Ignores stream)
    (raw : RawFrame) :
    (receiveRaw limits hpack (reading.withServer server) raw).1 =
        (receiveRaw limits hpack reading raw).1.withServer server ∧
      ((receiveRaw limits hpack (reading.withServer server) raw).2 =
          (receiveRaw limits hpack reading raw).2 ∨
        (receiveRaw limits hpack (reading.withServer server) raw).2 = none) := by
  have streamError : ∀ stream, (reading.withServer server).streamError stream =
      (reading.streamError stream).withServer server := fun stream => by
    unfold Reading.streamError Reading.withServer
    dsimp only
    split <;> rfl
  unfold receiveRaw
  split
  · split
    · exact ⟨rfl, .inl rfl⟩
    · exact ⟨streamError _, .inl rfl⟩
  cases readFrame raw with
  | error error =>
    cases error with
    | connection code => exact ⟨rfl, .inl rfl⟩
    | stream stream code => exact ⟨streamError stream, .inl rfl⟩
  | ok frame =>
    dsimp only [Reading.withServer]
    cases assembled : assemble reading.receiving frame with
    | error code => exact ⟨rfl, .inl rfl⟩
    | ok result =>
      obtain ⟨receiving, piece⟩ := result
      cases piece with
      | none => exact ⟨rfl, .inl rfl⟩
      | some piece =>
        have moved := (receive_receives limits reading.state
          (assemble_proper assembled)).with_server server
        dsimp only
        cases received : receive limits hpack reading.state piece with
        | error code =>
          rw [received] at moved
          rw [← moved.eq_receive unique]
          exact ⟨rfl, .inl rfl⟩
        | next client arrived =>
          rw [received] at moved
          obtain ⟨arrived', receives, same⟩ := moved
          rw [← receives.eq_receive unique]
          exact ⟨rfl, same ignores⟩

theorem receiveFrames_server (unique : hpack.Unique) (reading : Reading hpack.Table)
    (server : ServerSide hpack.Table)
    (ignores : ∀ stream, reading.state.server.Ignores stream → server.Ignores stream)
    (frames : List (RawFrame × Bytes)) :
    (receiveFrames limits hpack (reading.withServer server) frames).1 =
        (receiveFrames limits hpack reading frames).1.withServer server ∧
      (receiveFrames limits hpack (reading.withServer server) frames).2.Sublist
        (receiveFrames limits hpack reading frames).2 := by
  induction frames generalizing reading with
  | nil => exact ⟨rfl, .slnil⟩
  | cons frame frames ih =>
    obtain ⟨raw, octets⟩ := frame
    obtain ⟨one, arrived⟩ := receiveRaw_server (limits := limits) unique reading server ignores raw
    have same := (receiveRaw_same (limits := limits) reading raw).server
    obtain ⟨all, rest⟩ := ih (receiveRaw limits hpack reading raw).1 (by rw [same]; exact ignores)
    unfold receiveFrames
    by_cases failed : reading.failed = true
    · rw [ite_eq_left (show (reading.withServer server).failed = true from failed),
        ite_eq_left failed]
      exact ⟨rfl, .slnil⟩
    · rw [ite_eq_right (show ¬ (reading.withServer server).failed = true from failed),
        ite_eq_right failed]
      dsimp only
      rw [one]
      refine ⟨all, ?_⟩
      rcases arrived with same | none
      · rw [same]; exact (List.Sublist.refl _).append rest
      · rw [none]; exact (List.nil_sublist _).append rest

/-- What the octets of the client do, for another side of the server. -/
theorem Reading.readAll_server (unique : hpack.Unique) (reading : Reading hpack.Table)
    (server : ServerSide hpack.Table)
    (ignores : ∀ stream, reading.state.server.Ignores stream → server.Ignores stream)
    (octets : Bytes) :
    ((reading.withServer server).readAll limits hpack octets).1 =
        (reading.readAll limits hpack octets).1.withServer server ∧
      ((reading.withServer server).readAll limits hpack octets).2.Sublist
        (reading.readAll limits hpack octets).2 :=
  receiveFrames_server unique { reading with received := (rawFrames octets).2 } server ignores
    (rawFrames octets).1

theorem Reading.readAll_same (reading : Reading hpack.Table) (octets : Bytes) :
    reading.SameServer (reading.readAll limits hpack octets).1 :=
  have same := receiveFrames_same (limits := limits)
    { reading with received := (rawFrames octets).2 } (rawFrames octets).1
  ⟨same.server, same.prefaced, same.sent, same.sending, same.junk⟩

theorem Reading.readAll_grows (reading : Reading hpack.Table) (octets : Bytes) :
    reading.state.client.Grows (reading.readAll limits hpack octets).1.state.client :=
  (receiveFrames_grows { reading with received := (rawFrames octets).2 } (rawFrames octets).1)

/-- Octets that come in two parts. -/
theorem Reading.readAll_two (reading : Reading hpack.Table) (octets more : Bytes) :
    reading.readAll limits hpack (octets ++ more) =
      (((reading.readAll limits hpack octets).1.readAll limits hpack
          ((reading.readAll limits hpack octets).1.received ++ more)).1,
        (reading.readAll limits hpack octets).2 ++
          ((reading.readAll limits hpack octets).1.readAll limits hpack
            ((reading.readAll limits hpack octets).1.received ++ more)).2) := by
  unfold Reading.readAll
  simp only [receiveFrames_received]
  rw [rawFrames_append]
  simp only [receiveFrames_append]

/-! ## A server that is behind -/

/-- The server has read what the client has sent up to the reading `seen`, and `octets` have
arrived after it that the server has not read. `now` is the reading that the history has. The
server sends whole pieces, one after the other, and nothing that it may not send. -/
structure Behind (limits : Limits) (hpack : Compression) (now seen : Reading hpack.Table)
    (octets : Bytes) : Prop where
  /-- The history has read what the server has read, and then `octets`. After an error of the
  connection, it does not matter which octets are left. -/
  reads : ∃ received, now = { (seen.readAll limits hpack octets).1 with received } ∧
    (now.failed = false → received = (seen.readAll limits hpack octets).1.received)
  /-- The client's preface has arrived. -/
  prefaced : seen.prefaced = true
  /-- The server stops when it reads an error of the connection. -/
  alive : seen.failed = false
  whole : seen.sent = []
  between : seen.sending = none
  clean : seen.junk = false
  sound : seen.state.Sound

/-- The requests in the octets that the server has not read. They have arrived, by the history. -/
noncomputable def Reading.waiting (limits : Limits) (hpack : Compression)
    (seen : Reading hpack.Table) (octets : Bytes) : List (Nat × Except Refusal Request) :=
  (seen.readAll limits hpack octets).2

/-- More octets arrive. -/
theorem Behind.receive {now seen : Reading hpack.Table} {octets : Bytes}
    (behind : Behind limits hpack now seen octets) (more : Bytes) :
    Behind limits hpack (now.receive limits hpack more).1 seen (octets ++ more) ∧
      seen.waiting limits hpack (octets ++ more) =
        seen.waiting limits hpack octets ++ (now.receive limits hpack more).2 := by
  obtain ⟨⟨received, isNow, left⟩, prefaced, alive, whole, between, clean, sound⟩ := behind
  have same := Reading.readAll_same (limits := limits) seen octets
  have two := Reading.readAll_two (limits := limits) seen octets more
  unfold Reading.waiting
  generalize seen.readAll limits hpack octets = first at isNow left same two ⊢
  cases failed : first.1.failed with
  | true =>
    have stays : now.receive limits hpack more = (now, []) := by
      unfold Reading.receive
      rw [ite_eq_left (by rw [isNow]; exact failed)]
    have after : ∀ octets, first.1.readAll limits hpack octets =
        ({ first.1 with received := (rawFrames octets).2 }, []) := fun octets =>
      receiveFrames_failed (reading := { first.1 with received := (rawFrames octets).2 }) failed _
    rw [stays, two, after]
    refine ⟨⟨⟨received, ?_, fun alive => ?_⟩, prefaced, alive, whole, between, clean, sound⟩, rfl⟩
    · rw [isNow, two, after]
    · rw [isNow] at alive
      exact absurd alive (by simp [failed])
  | false =>
    have isNow : now = first.1 := by rw [isNow, left (by rw [isNow]; exact failed)]
    subst isNow
    rw [Reading.receive_eq_readAll (same.prefaced.trans prefaced) failed, two]
    exact ⟨⟨⟨_, by rw [two], fun _ => by rw [two]⟩, prefaced, alive, whole, between, clean, sound⟩,
      rfl⟩

/-- What the server has read after the next step, the octets that it has not read then, and the
request that the step completes. `none`: the client has made an error of the connection. -/
noncomputable def Reading.afterStep (limits : Limits) (hpack : Compression)
    (seen : Reading hpack.Table) (octets : Bytes) :
    Step → Option (Reading hpack.Table × Bytes × Option (Nat × Except Refusal Request))
  | .more => some (seen, octets, none)
  | .part receiving rest => some ({ seen with receiving }, rest, none)
  | .piece piece rest =>
    match H2.receive limits hpack seen.state piece with
    | .next client arrived =>
      some ({ seen with receiving := none, state := { seen.state with client } }, rest, arrived)
    | .error _ => none
  | .streamError stream _ rest => some (seen.streamError stream, rest, none)
  | .connectionError _ => none

/-- An error of a stream is not in the middle of a field block. -/
theorem nextStep_streamError {maxBlock stream : Nat} {code : ErrorCode}
    {receiving : Option Unfinished} {octets rest : Bytes}
    (step : nextStep maxBlock receiving octets = .streamError stream code rest) :
    receiving = none := by
  unfold nextStep at step
  split at step
  · cases step
  · split at step
    · cases step
    · split at step
      · cases step
      · unfold frameStep at step
        split at step
        · cases step
        · split at step
          · cases step
          · next notIn => simpa using notIn
        · split at step
          · cases step
          · split at step
            · cases step
            · split at step <;> cases step

/-- If the server needs more octets, no whole frame has arrived. -/
theorem rawFrames_more {maxBlock : Nat} {receiving : Option Unfinished} {octets : Bytes}
    (step : nextStep maxBlock receiving octets = .more) : (rawFrames octets).1 = [] := by
  have none : readRaw octets = none := by
    cases isRaw : readRaw octets with
    | none => rfl
    | some read =>
      obtain ⟨raw, rest⟩ := read
      unfold nextStep announced at step
      have long : ¬ octets.length < 9 := by
        unfold readRaw at isRaw
        split at isRaw
        · simp
        · cases isRaw
      rw [ite_eq_right long, isRaw] at step
      dsimp only at step
      split at step
      · cases step
      unfold frameStep at step
      repeat' split at step
      all_goals cases step
  unfold rawFrames
  cases octets.length with
  | zero => rfl
  | succ n => unfold rawFramesWith; rw [none]
/-- A piece that a step has read is one that `Receives` speaks of. -/
theorem nextStep_proper {maxBlock : Nat} {receiving : Option Unfinished} {octets rest : Bytes}
    {piece : Piece} (step : nextStep maxBlock receiving octets = .piece piece rest) :
    piece.Proper := by
  unfold nextStep at step
  split at step
  · cases step
  · split at step
    · cases step
    · split at step
      · cases step
      · unfold frameStep at step
        split at step
        · cases step
        · split at step <;> cases step
        · split at step
          · cases step
          · next assembled =>
            split at step
            · cases step
            · split at step
              · cases step; exact assemble_proper assembled
              · cases step

/-- A server that has read further. -/
theorem Behind.of_reads {now seen next : Reading hpack.Table} {octets rest : Bytes}
    (behind : Behind limits hpack now seen octets)
    (reads : (seen.readAll limits hpack octets).1 = (next.readAll limits hpack rest).1)
    (same : seen.SameServer next) (alive : next.failed = false)
    (grows : seen.state.client.Grows next.state.client) : Behind limits hpack now next rest where
  reads := reads ▸ behind.reads
  prefaced := same.prefaced.trans behind.prefaced
  alive := alive
  whole := same.sent.trans behind.whole
  between := same.sending.trans behind.between
  clean := same.junk.trans behind.clean
  sound := by
    have sound := behind.sound.grows grows
    unfold State.Sound at sound ⊢
    rw [same.server]
    exact sound

/-- The server reads the next frame: it is less behind. If the frame completes a request, that is
the first of those that were waiting. -/
theorem Behind.step {now seen next : Reading hpack.Table} {octets rest : Bytes}
    {arrived : Option (Nat × Except Refusal Request)} (maxBlock : Nat)
    (behind : Behind limits hpack now seen octets)
    (step : seen.afterStep limits hpack octets (nextStep maxBlock seen.receiving octets) =
      some (next, rest, arrived)) :
    Behind limits hpack now next rest ∧
      seen.waiting limits hpack octets = arrived.toList ++ next.waiting limits hpack rest := by
  have follows := Reading.readAll_step (limits := limits) maxBlock behind.alive octets
  unfold Reading.waiting
  cases found : nextStep maxBlock seen.receiving octets with
  | more =>
    rw [found] at step
    cases step
    exact ⟨behind, rfl⟩
  | part receiving rest' =>
    rw [found] at step follows
    cases step
    unfold Reading.Follows at follows
    exact ⟨behind.of_reads (congrArg Prod.fst follows) ⟨rfl, rfl, rfl, rfl, rfl⟩ behind.alive
      (.refl _), congrArg Prod.snd follows⟩
  | piece piece rest' =>
    rw [found] at step follows
    unfold Reading.Follows at follows
    unfold Reading.afterStep at step
    dsimp only at step follows
    cases received : H2.receive limits hpack seen.state piece with
    | error code => rw [received] at step; cases step
    | next client arrived' =>
      rw [received] at step follows
      cases step
      have receives := receive_receives limits seen.state (nextStep_proper found)
      rw [received] at receives
      dsimp only at follows
      exact ⟨behind.of_reads (by rw [follows]) ⟨rfl, rfl, rfl, rfl, rfl⟩ behind.alive
        receives.grows, by rw [follows]⟩
  | streamError stream code rest' =>
    rw [found] at step follows
    cases step
    unfold Reading.Follows at follows
    refine ⟨behind.of_reads (congrArg Prod.fst follows) (seen.streamError_same stream) ?_
      (seen.streamError_grows stream), congrArg Prod.snd follows⟩
    unfold Reading.streamError
    rw [nextStep_streamError found]
    exact behind.alive
  | connectionError code => rw [found] at step; cases step

/-! ## What the server sends -/

/-- `octets` are those of a piece that the server sends to a client with the settings `peer`: a
field block in frames of at most `size` octets, or a frame. -/
inductive Encodes (peer : Settings) : Piece → Bytes → Prop
  | block {stream size : Nat} {endStream : Bool} {block : Bytes}
      (isStream : stream ≠ 0 ∧ stream < 2 ^ 31) (fits : 0 < size ∧ size < 2 ^ 24)
      (allowed : size ≤ peer.maxFrameSize) :
      Encodes peer (.block stream endStream block) (encodeBlock stream endStream block size)
  | frame {frame : Frame} (alone : assemble none frame = .ok (none, some (.frame frame)))
      (sendable : frame.Sendable) (small : frame.payloadLength < 2 ^ 24)
      (allowed : frame.payloadLength ≤ peer.maxFrameSize) :
      Encodes peer (.frame frame) frame.encode

/-- The server may send `octets`, if the connection is in the state `state`: they are pieces, one
after the other, each of which `Sends` allows. They show `parts` to the client, and then the
server's side is `last`. -/
inductive MaySendAll (hpack : Compression) :
    State hpack.Table → Bytes → ServerSide hpack.Table → List (Nat × Part) → Prop
  | nothing {state : State hpack.Table} : MaySendAll hpack state [] state.server []
  | piece {state : State hpack.Table} {piece : Piece} {octets more : Bytes}
      {server last : ServerSide hpack.Table} {parts others : List (Nat × Part)}
      (encodes : Encodes state.peer piece octets) (sends : Sends hpack state piece server parts)
      (rest : MaySendAll hpack { state with server } more last others) :
      MaySendAll hpack state (octets ++ more) last (parts ++ others)

theorem MaySendAll.one {state : State hpack.Table} {piece : Piece} {octets : Bytes}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (encodes : Encodes state.peer piece octets) (sends : Sends hpack state piece server parts) :
    MaySendAll hpack state octets server parts := by
  have all := MaySendAll.piece encodes sends .nothing
  rwa [List.append_nil, List.append_nil] at all

/-- What the octets of a piece do to the reading of the client: what `Sends` says. -/
theorem Encodes.send (unique : hpack.Unique) {connection : Conn} {now : Reading hpack.Table}
    {piece : Piece} {octets : Bytes} {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (encodes : Encodes now.state.peer piece octets)
    (whole : now.sent = []) (between : now.sending = none) (clean : now.junk = false)
    (sends : Sends hpack now.state piece server parts) :
    now.send hpack connection octets =
      (now.withServer server, sentEvent connection false parts) := by
  cases encodes with
  | block isStream fits allowed =>
    exact Reading.send_block unique whole clean between isStream fits allowed sends
  | frame alone sendable small allowed =>
    rw [Reading.send_frame unique whole clean ⟨sendable, allowed⟩ small
      (by rw [between]; exact alone) sends]
    unfold Reading.withServer
    rw [← between]

theorem sentEvent_append (connection : Conn) (first second : List (Nat × Part)) :
    sentEvent connection false first ++ sentEvent connection false second =
      sentEvent connection false (first ++ second) := by
  have all : ∀ parts : List (Nat × Part),
      sentEvent connection false parts = responsesOf connection parts := fun parts => by
    simp [sentEvent]
  rw [all, all, all]
  induction first with
  | nil => rfl
  | cons part first ih =>
    obtain ⟨stream, part⟩ := part
    cases part <;> simp [responsesOf, ih]

/-- What the server may send by what it has read, it may send, and it does the same: the
client's side has only grown since. -/
theorem MaySendAll.send (unique : hpack.Unique) {connection : Conn} {state : State hpack.Table}
    {octets : Bytes} {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (maySend : MaySendAll hpack state octets server parts) :
    ∀ {now : Reading hpack.Table}, now.sent = [] → now.sending = none → now.junk = false →
      state.Sound → state.client.Grows now.state.client → now.state.server = state.server →
      now.send hpack connection octets =
          (now.withServer server, sentEvent connection false parts) ∧
        State.Sound { state with server } ∧
        ∀ stream, state.server.Ignores stream → server.Ignores stream := by
  induction maySend with
  | nothing =>
    intro now whole between clean sound grows same
    refine ⟨?_, sound, fun _ => id⟩
    rw [Reading.send_nothing whole clean]
    unfold Reading.withServer
    rw [← same]
    rfl
  | @piece state piece octets more server last parts others encodes sends rest ih =>
    intro now whole between clean sound grows same
    have isState : now.state = { state with client := now.state.client } := by
      rw [← same]
    have peer : now.state.peer = state.peer := by
      rw [isState]; exact State.peer_grows sound grows
    have first := Encodes.send unique (connection := connection) (peer ▸ encodes) whole between
      clean (by rw [isState]; exact sends.of_grows sound grows)
    obtain ⟨second, soundly, ignores⟩ := ih (now := now.withServer server) whole between clean
      (sends.sound sound) grows rfl
    refine ⟨?_, soundly, fun stream ignored => ignores stream (sends.ignores stream ignored)⟩
    rw [Reading.send_two _ _ (by rw [first]; exact clean), first]
    dsimp only
    rw [second, sentEvent_append]
    rfl

/-- The server has sent whole frames, by the history. -/
theorem Behind.now_whole {now seen : Reading hpack.Table} {octets : Bytes}
    (behind : Behind limits hpack now seen octets) : now.sent = [] := by
  obtain ⟨received, isNow, -⟩ := behind.reads
  rw [isNow]
  exact (Reading.readAll_same seen octets).sent.trans behind.whole

/-- The server has sent nothing that it may not send, by the history. -/
theorem Behind.now_clean {now seen : Reading hpack.Table} {octets : Bytes}
    (behind : Behind limits hpack now seen octets) : now.junk = false := by
  obtain ⟨received, isNow, -⟩ := behind.reads
  rw [isNow]
  exact (Reading.readAll_same seen octets).junk.trans behind.clean

/-- The server sends octets that it may send by what it has read. They do to the reading of the
history what `Sends` says. The server is no less behind than before, and no more requests are
waiting: if the server says that it ignores a stream, the request on it does not arrive. -/
theorem Behind.send (unique : hpack.Unique) {connection : Conn} {now seen : Reading hpack.Table}
    {octets out : Bytes} {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (behind : Behind limits hpack now seen octets)
    (maySend : MaySendAll hpack seen.state out server parts) :
    now.send hpack connection out =
        (now.withServer server, sentEvent connection false parts) ∧
      Behind limits hpack (now.withServer server) (seen.withServer server) octets ∧
      ((seen.withServer server).waiting limits hpack octets).Sublist
        (seen.waiting limits hpack octets) := by
  have same := Reading.readAll_same (limits := limits) seen octets
  obtain ⟨received, isNow, left⟩ := behind.reads
  have client : now.state = (seen.readAll limits hpack octets).1.state := by rw [isNow]
  obtain ⟨sent, sound, ignores⟩ := maySend.send unique (connection := connection) (now := now)
    behind.now_whole (by rw [isNow]; exact same.sending.trans behind.between) behind.now_clean
    behind.sound (by rw [client]; exact seen.readAll_grows octets)
    (by rw [client]; exact same.server)
  obtain ⟨reads, waiting⟩ := Reading.readAll_server (limits := limits) unique seen server ignores
    octets
  refine ⟨sent, ⟨⟨received, ?_, ?_⟩, behind.prefaced, behind.alive, behind.whole, behind.between,
    behind.clean, sound⟩, waiting⟩
  · rw [reads, isNow]; rfl
  · rw [reads]; exact left

end Wandler.H2
