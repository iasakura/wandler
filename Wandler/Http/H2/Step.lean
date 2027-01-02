/-
Reading the octets of a client one frame at a time, as a server does it.

`Reading.receive` (`Wandler/Http/H2/History.lean`) says what octets do when they arrive: all whole
frames among them, at once. A server takes the frames one by one, later. `nextStep` is one such
step, without the state of the connection: the octets that are left, and the field block that has
not ended. The Go method `Reader.Next` computes it (`Wandler/Proof/H2.lean`).

`Reading.readAll_step` says that the steps read what `Reading.receive` reads. A server may also stop
where the specification goes on: `nextStep` has two limits, on a frame and on a field block.
-/
module

public import Wandler.Http.H2.HistoryFacts

@[expose] public section

namespace Wandler.H2

/-! ## One step -/

/-- 4.1: the length of the payload, as the frame header at the start of the octets says it. `none`
while octets of the header are missing. -/
def announced (octets : Bytes) : Option Nat :=
  if octets.length < 9 then none else some (uint (octets.take 3))

/-- What a server does with the next frame of the octets that it has received. `rest` is what
follows the frame. -/
inductive Step where
  /-- The frame has not arrived. -/
  | more
  /-- The frame is a part of a field block that goes on. -/
  | part (receiving : Option Unfinished) (rest : Bytes)
  /-- The frame is a piece, or ends one. -/
  | piece (piece : Piece) (rest : Bytes)
  /-- 5.4.2: the frame is an error of its stream. -/
  | streamError (stream : Nat) (code : ErrorCode) (rest : Bytes)
  /-- 5.4.1: the frame is an error of the connection. Nothing after it is read. -/
  | connectionError (code : ErrorCode)
deriving Repr, DecidableEq

/-- The length of the field block that a frame has begun, continued or ended, if it is a frame of a
field block (`assemble`). -/
def blockLength : Option Unfinished → Option Piece → Nat
  | some block, _ => block.fragments.length
  | none, some (.block _ _ block) => block.length
  | none, _ => 0

/-- The step for a frame that has arrived. -/
def frameStep (maxBlock : Nat) (receiving : Option Unfinished) (raw : RawFrame) (rest : Bytes) :
    Step :=
  match readFrame raw with
  | .error (.connection code) => .connectionError code
  -- 6.2: in the middle of a field block, any frame but CONTINUATION is an error of the connection.
  | .error (.stream stream code) =>
    if receiving.isSome then .connectionError .protocolError else .streamError stream code rest
  | .ok frame =>
    match assemble receiving frame with
    | .error code => .connectionError code
    | .ok (receiving, piece) =>
      if maxBlock < blockLength receiving piece then .connectionError .enhanceYourCalm
      else
        match piece with
        | some piece => .piece piece rest
        | none => .part receiving rest

/-- The next step of a server that has received `octets`, and before them the part `receiving` of a
field block.

4.2: a frame that is too long is an error of the connection, as soon as its header has arrived. For
some frames it is only an error of the stream, but 5.4.1 says: "an endpoint MAY choose to treat a
stream error as a connection error". A field block of more than `maxBlock` octets is one too. Its
length is not in any header, so without a limit a client could make a server keep octets without
end (10.5). -/
def nextStep (maxBlock : Nat) (receiving : Option Unfinished) (octets : Bytes) : Step :=
  match announced octets with
  | none => .more
  | some length =>
    if serverSettings.maxFrameSize < length then .connectionError .frameSizeError
    else
      match readRaw octets with
      | none => .more
      | some (raw, rest) => frameStep maxBlock receiving raw rest

/-- An error of a stream that the reader finds names an error, and does not say that the server has
refused the stream. -/
theorem nextStep_code {maxBlock stream : Nat} {code : ErrorCode}
    {receiving : Option Unfinished} {octets rest : Bytes}
    (step : nextStep maxBlock receiving octets = .streamError stream code rest) :
    code ≠ .refusedStream ∧ code ≠ .noError := by
  have reads : ∀ {raw : RawFrame}, readFrame raw = .error (.stream stream code) →
      code ≠ .refusedStream ∧ code ≠ .noError := by
    intro raw reads
    unfold readFrame at reads
    repeat' split at reads
    all_goals
      try unfold readData at reads
      try unfold readHeaders at reads
      try unfold readPriorityFrame at reads
      try unfold readRstStream at reads
      try unfold readSettingsFrame at reads
      try unfold readPushPromise at reads
      try unfold readPing at reads
      try unfold readGoaway at reads
      try unfold readWindowUpdate at reads
      try unfold readContinuation at reads
      repeat' split at reads
      all_goals cases reads <;> decide
  unfold nextStep frameStep at step
  repeat' split at step
  all_goals cases step
  next isError _ => exact reads isError

/-- 8.7: no error of a stream that the reader finds says that the server has refused the stream. -/
theorem nextStep_notRefused {maxBlock stream : Nat} {code : ErrorCode}
    {receiving : Option Unfinished} {octets rest : Bytes}
    (step : nextStep maxBlock receiving octets = .streamError stream code rest) :
    code ≠ .refusedStream :=
  (nextStep_code step).1

/-- 8.1: no error of a stream that the reader finds is NO_ERROR. -/
theorem nextStep_notNoError {maxBlock stream : Nat} {code : ErrorCode}
    {receiving : Option Unfinished} {octets rest : Bytes}
    (step : nextStep maxBlock receiving octets = .streamError stream code rest) :
    code ≠ .noError :=
  (nextStep_code step).2

/-! ## What is read fits the words of a program -/

/-- The numbers of a frame that has arrived are as large as their fields allow, and its payload has
at most `longest` octets. -/
def Frame.Fits (longest : Nat) : Frame → Prop
  | .data stream _ content padding =>
    stream ≠ 0 ∧ stream < 2 ^ 31 ∧ dataLength content padding ≤ longest
  | .headers stream _ _ _ fragment _ => stream ≠ 0 ∧ stream < 2 ^ 31 ∧ fragment.length ≤ longest
  | .priority stream _ => stream ≠ 0 ∧ stream < 2 ^ 31
  | .rstStream stream code => stream ≠ 0 ∧ stream < 2 ^ 31 ∧ code < 2 ^ 32
  | .settings list =>
    list.length ≤ longest ∧ ∀ setting ∈ list, setting.1 < 2 ^ 16 ∧ setting.2 < 2 ^ 32
  | .settingsAck => True
  | .pushPromise stream _ _ _ _ => stream ≠ 0 ∧ stream < 2 ^ 31
  | .ping _ octets => octets.length = 8
  | .goaway last code _ => last < 2 ^ 31 ∧ code < 2 ^ 32
  | .windowUpdate stream increment => stream < 2 ^ 31 ∧ increment ≠ 0 ∧ increment < 2 ^ 31
  | .continuation stream _ fragment => stream ≠ 0 ∧ stream < 2 ^ 31 ∧ fragment.length ≤ longest
  | .unknown type stream _ => 0x09 < type ∧ type < 256 ∧ stream < 2 ^ 31

/-- A part of a field block that a server with the limit `maxBlock` has read. -/
def Unfinished.Fits (maxBlock : Nat) (block : Unfinished) : Prop :=
  block.stream ≠ 0 ∧ block.stream < 2 ^ 31 ∧ block.fragments.length ≤ maxBlock

/-- A piece that a server with the limit `maxBlock` has read. -/
def Piece.Fits (maxBlock : Nat) : Piece → Prop
  | .block id _ octets => id ≠ 0 ∧ id < 2 ^ 31 ∧ octets.length ≤ maxBlock
  | .frame other => other.Fits serverSettings.maxFrameSize

theorem uint_lt_of_length {octets : Bytes} {size : Nat} (length : octets.length = size) :
    uint octets < 256 ^ size := by rw [← length]; exact uint_lt octets

theorem areSettings_fits {octets : Bytes} {list : List (Nat × Nat)} (h : AreSettings octets list) :
    list.length ≤ octets.length ∧ ∀ setting ∈ list, setting.1 < 2 ^ 16 ∧ setting.2 < 2 ^ 32 := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, by simp⟩
  | cons two four _ ih =>
    refine ⟨by simp only [List.length_cons, List.length_append]; omega, fun setting mem => ?_⟩
    cases mem with
    | head => exact ⟨uint_lt_of_length two, uint_lt_of_length four⟩
    | tail _ mem => exact ih.2 setting mem

/-- 6.9.1: a DATA frame counts with its whole payload. -/
theorem IsPadded.dataLength {padded : Bool} {payload content : Bytes} {padding : Option Bytes}
    (h : IsPadded padded payload content padding) :
    dataLength content padding = payload.length := by
  cases h <;> simp [H2.dataLength] <;> omega

theorem IsHeadersContent.length_le {hasPriority : Bool} {content fragment : Bytes}
    {priority : Option Priority} (h : IsHeadersContent hasPriority content priority fragment) :
    fragment.length ≤ content.length := by
  cases h <;> simp

theorem readFrame_fits {raw : RawFrame} {frame : Frame} {longest : Nat} (isType : raw.type < 256)
    (isStream : raw.stream < 2 ^ 31) (small : raw.payload.length ≤ longest)
    (read : readFrame raw = .ok frame) : frame.Fits longest := by
  have isFrame : IsFrame raw frame := by
    have := readFrame_agrees raw
    rw [read] at this
    exact this
  cases isFrame with
  | data _ stream padded => exact ⟨stream, isStream, by rw [padded.dataLength]; exact small⟩
  | headers _ stream padded content =>
    refine ⟨stream, isStream, ?_⟩
    have := padded.dataLength
    have := content.length_le
    unfold dataLength at *
    omega
  | priority _ stream _ => exact ⟨stream, isStream⟩
  | rstStream _ stream four => exact ⟨stream, isStream, uint_lt_of_length four⟩
  | settings _ _ _ settings =>
    have := areSettings_fits settings
    exact ⟨by omega, this.2⟩
  | settingsAck => trivial
  | pushPromise _ stream _ _ => exact ⟨stream, isStream⟩
  | ping _ _ eight => exact eight
  | goaway _ _ _ first four => exact ⟨first.2.2, uint_lt_of_length four⟩
  | windowUpdate _ bit positive => exact ⟨isStream, positive, bit.2.2⟩
  | continuation _ stream => exact ⟨stream, isStream, small⟩
  | unknown other => exact ⟨other, isType, isStream⟩

/-- 5.4.2: an error of a stream is of the stream of the frame, and that is not 0. -/
theorem readFrame_streamError {raw : RawFrame} {stream : Nat} {code : ErrorCode}
    (read : readFrame raw = .error (.stream stream code)) :
    stream = raw.stream ∧ raw.stream ≠ 0 := by
  unfold readFrame at read
  repeat' split at read
  all_goals
    first
      | unfold readData at read
      | unfold readHeaders at read
      | unfold readPriorityFrame at read
      | unfold readRstStream at read
      | unfold readSettingsFrame at read
      | unfold readPushPromise at read
      | unfold readPing at read
      | unfold readGoaway at read
      | unfold readWindowUpdate at read
      | unfold readContinuation at read
      | skip
    repeat' split at read
    all_goals
      cases read
      try exact ⟨rfl, by assumption⟩

/-- A frame that fits, after a part that fits, makes a part or a piece that fits. -/
theorem assemble_fits {maxBlock : Nat} {receiving after : Option Unfinished} {frame : Frame}
    {piece : Option Piece} (isFrame : frame.Fits serverSettings.maxFrameSize)
    (isPart : ∀ block ∈ receiving, block.Fits maxBlock)
    (result : assemble receiving frame = .ok (after, piece))
    (small : ¬ maxBlock < blockLength after piece) :
    (∀ block ∈ after, block.Fits maxBlock) ∧ ∀ found ∈ piece, found.Fits maxBlock := by
  replace small := Nat.not_lt.1 small
  unfold assemble at result
  split at result
  · cases result
    exact ⟨by simp, fun _ mem => by cases mem; exact ⟨isFrame.1, isFrame.2.1, small⟩⟩
  · cases result
    exact ⟨fun _ mem => by cases mem; exact ⟨isFrame.1, isFrame.2.1, small⟩, by simp⟩
  · cases result
  · cases result
    exact ⟨by simp, fun _ mem => by cases mem; exact isFrame⟩
  · next block _ _ _ =>
    have before := isPart block rfl
    split at result
    · split at result
      · cases result
        exact ⟨by simp, fun _ mem => by cases mem; exact ⟨before.1, before.2.1, small⟩⟩
      · cases result
        exact ⟨fun _ mem => by cases mem; exact ⟨before.1, before.2.1, small⟩, by simp⟩
    · cases result
  · cases result

/-! ## Frames of octets, one at a time -/

theorem readRaw_cases (octets : Bytes) :
    (octets.length < 9 ∧ readRaw octets = none) ∨
      ∃ header rest : Bytes, header.length = 9 ∧ octets = header ++ rest ∧
        readRaw octets =
          if rest.length < uint (header.take 3) then none
          else
            some (⟨(header.getD 3 0).toNat, header.getD 4 0, (readBit31 (header.drop 5)).1,
                (readBit31 (header.drop 5)).2, rest.take (uint (header.take 3))⟩,
              rest.drop (uint (header.take 3))) := by
  by_cases short : octets.length < 9
  · refine .inl ⟨short, ?_⟩
    unfold readRaw
    split
    · simp at short; omega
    · rfl
  · refine .inr ⟨octets.take 9, octets.drop 9, by simp; omega, (List.take_append_drop 9 _).symm, ?_⟩
    match octets, short with
    | l0 :: l1 :: l2 :: type :: flags :: i0 :: i1 :: i2 :: i3 :: rest, _ => rfl
    | [], short | [_], short | [_, _], short | [_, _, _], short | [_, _, _, _], short
    | [_, _, _, _, _], short | [_, _, _, _, _, _], short | [_, _, _, _, _, _, _], short
    | [_, _, _, _, _, _, _, _], short => simp at short

/-- The header says how long the payload is. -/
theorem announced_of_readRaw {octets rest : Bytes} {raw : RawFrame}
    (read : readRaw octets = some (raw, rest)) : announced octets = some raw.payload.length := by
  obtain ⟨-, none⟩ | ⟨header, after, length, rfl, whole⟩ := readRaw_cases octets
  · rw [none] at read; cases read
  · rw [whole] at read
    split at read
    · cases read
    · next enough =>
      cases read
      unfold announced
      rw [ite_eq_right (by simp; omega), List.take_append_of_le_length (by omega)]
      simp only [List.length_take, Option.some.injEq]
      omega

theorem readRaw_shorter {octets rest : Bytes} {raw : RawFrame}
    (read : readRaw octets = some (raw, rest)) : rest.length < octets.length := by
  obtain ⟨-, none⟩ | ⟨header, after, length, rfl, whole⟩ := readRaw_cases octets
  · rw [none] at read; cases read
  · rw [whole] at read
    split at read
    · cases read
    · cases read
      simp only [List.length_drop, List.length_append]
      omega

/-- More fuel than octets changes nothing. -/
theorem rawFramesWith_enough {fuel : Nat} {octets : Bytes} (enough : octets.length ≤ fuel) :
    rawFramesWith fuel octets = rawFrames octets := by
  have both : ∀ (n first second : Nat) (octets : Bytes), octets.length ≤ n →
      octets.length ≤ first → octets.length ≤ second →
      rawFramesWith first octets = rawFramesWith second octets := by
    intro n
    induction n with
    | zero =>
      intro first second octets none _ _
      cases List.length_eq_zero_iff.1 (Nat.le_zero.1 none)
      rw [rawFramesWith_nil, rawFramesWith_nil]
    | succ n ih =>
      intro first second octets bound isFirst isSecond
      cases octets with
      | nil => rw [rawFramesWith_nil, rawFramesWith_nil]
      | cons octet octets =>
        rw [List.length_cons] at bound isFirst isSecond
        obtain ⟨first, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := first) (by omega)
        obtain ⟨second, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := second) (by omega)
        unfold rawFramesWith
        cases read : readRaw (octet :: octets) with
        | none => rfl
        | some found =>
          obtain ⟨raw, rest⟩ := found
          have shorter := readRaw_shorter read
          rw [List.length_cons] at shorter
          dsimp only
          rw [ih first second rest (by omega) (by omega) (by omega)]
  exact both _ _ _ octets (Nat.le_refl _) enough (Nat.le_refl _)

theorem rawFrames_none {octets : Bytes} (read : readRaw octets = none) :
    rawFrames octets = ([], octets) := by
  unfold rawFrames
  cases octets.length with
  | zero => rfl
  | succ fuel => simp [rawFramesWith, read]

theorem rawFrames_some {octets rest : Bytes} {raw : RawFrame}
    (read : readRaw octets = some (raw, rest)) :
    rawFrames octets =
      ((raw, octets.take (octets.length - rest.length)) :: (rawFrames rest).1,
        (rawFrames rest).2) := by
  have shorter := readRaw_shorter read
  obtain ⟨fuel, isFuel⟩ := Nat.exists_eq_succ_of_ne_zero (n := octets.length) (by omega)
  conv => lhs; unfold rawFrames; rw [isFuel]
  simp only [rawFramesWith, read]
  rw [rawFramesWith_enough (by omega)]

/-! ## The steps read what the history reads -/

variable {limits : Limits} {hpack : Compression}

/-- What the whole frames at the start of `octets` do, on a connection whose preface has arrived. -/
noncomputable def Reading.readAll (limits : Limits) (hpack : Compression)
    (reading : Reading hpack.Table)
    (octets : Bytes) : Reading hpack.Table × List (Nat × Except Refusal Request) :=
  receiveFrames limits hpack { reading with received := (rawFrames octets).2 } (rawFrames octets).1

/-- What the specification reads in `octets` is what the step says, and then what it reads in the
rest. Where a server stops with an error of the connection, the specification has one too, but for
the limits of `nextStep`. -/
def Reading.Follows (limits : Limits) (hpack : Compression) (reading : Reading hpack.Table)
    (octets : Bytes) :
    Step → Prop
  | .more => reading.readAll limits hpack octets = ({ reading with received := octets }, [])
  | .part receiving rest =>
    reading.readAll limits hpack octets = { reading with receiving }.readAll limits hpack rest
  | .piece piece rest =>
    match H2.receive limits hpack reading.state piece with
    | .next client arrived =>
      let next := { reading with
        receiving := none, state := { reading.state with client } }.readAll limits hpack rest
      reading.readAll limits hpack octets = (next.1, arrived.toList ++ next.2)
    | .error _ => (reading.readAll limits hpack octets).1.failed = true
  | .streamError stream _ rest =>
    reading.readAll limits hpack octets = (reading.streamError stream).readAll limits hpack rest
  | .connectionError code =>
    (code = .frameSizeError ∨ code = .enhanceYourCalm) ∨
      (reading.readAll limits hpack octets).1.failed = true

/-- Octets that arrive are read together with those that were left before. -/
theorem Reading.receive_eq_readAll {reading : Reading hpack.Table}
    (prefaced : reading.prefaced = true) (alive : reading.failed = false) (octets : Bytes) :
    reading.receive limits hpack octets =
      reading.readAll limits hpack (reading.received ++ octets) := by
  obtain ⟨state, _, received, receiving, _, sent, sending, junk⟩ := reading
  cases prefaced
  cases alive
  simp [Reading.receive, Reading.afterPreface, Reading.readAll]

/-- The octets before the last whole frame do not matter to what a frame does. -/
theorem receiveRaw_received (reading : Reading hpack.Table) (received : Bytes) (raw : RawFrame) :
    receiveRaw limits hpack { reading with received } raw =
      ({ (receiveRaw limits hpack reading raw).1 with received },
        (receiveRaw limits hpack reading raw).2) := by
  unfold receiveRaw Reading.streamError
  dsimp only
  repeat' split
  all_goals rfl

/-- The first frame, and then the others. -/
theorem readAll_cons {reading : Reading hpack.Table} {octets rest : Bytes} {raw : RawFrame}
    (alive : reading.failed = false) (read : readRaw octets = some (raw, rest)) :
    reading.readAll limits hpack octets =
      (((receiveRaw limits hpack reading raw).1.readAll limits hpack rest).1,
        (receiveRaw limits hpack reading raw).2.toList ++
          ((receiveRaw limits hpack reading raw).1.readAll limits hpack rest).2) := by
  unfold Reading.readAll
  rw [rawFrames_some read]
  simp only [receiveFrames]
  rw [ite_eq_right (by simp [alive]), receiveRaw_received]

/-- After an error of the connection nothing is read. -/
theorem readAll_failed {reading : Reading hpack.Table} (failed : reading.failed = true)
    (octets : Bytes) : (reading.readAll limits hpack octets).1.failed = true := by
  unfold Reading.readAll
  cases (rawFrames octets).1 <;> simp [receiveFrames, failed]

/-- A piece is the whole of what has not ended. -/
theorem assemble_piece {before after : Option Unfinished} {frame : Frame} {piece : Piece}
    (h : assemble before frame = .ok (after, some piece)) : after = none := by
  unfold assemble at h
  split at h
  all_goals first
    | (cases h; rfl)
    | (split at h <;> first | (split at h <;> cases h <;> rfl) | cases h)
    | cases h

/-- `frameStep` is `receiveRaw`, up to where `receive` is called. -/
theorem readAll_frameStep (maxBlock : Nat) {reading : Reading hpack.Table} {octets rest : Bytes}
    {raw : RawFrame} (alive : reading.failed = false)
    (read : readRaw octets = some (raw, rest))
    (small : raw.payload.length ≤ serverSettings.maxFrameSize) :
    reading.Follows limits hpack octets (frameStep maxBlock reading.receiving raw rest) := by
  have all := readAll_cons (limits := limits) alive read
  unfold receiveRaw at all
  rw [ite_eq_right (Nat.not_lt.2 small)] at all
  unfold frameStep
  cases parsed : readFrame raw with
  | error error =>
    rw [parsed] at all
    cases error with
    | connection code =>
      exact .inr (by rw [all]; exact readAll_failed rfl _)
    | stream stream code =>
      dsimp only at all ⊢
      cases middle : reading.receiving with
      | none => simpa [Reading.Follows] using all
      | some block =>
        refine .inr ?_
        rw [all]
        exact readAll_failed (by simp [Reading.streamError, middle]) _
  | ok frame =>
    rw [parsed] at all
    dsimp only at all ⊢
    cases assembled : assemble reading.receiving frame with
    | error code =>
      rw [assembled] at all
      exact .inr (by rw [all]; exact readAll_failed rfl _)
    | ok result =>
      obtain ⟨receiving, piece⟩ := result
      rw [assembled] at all
      dsimp only at all ⊢
      split
      · exact .inl (.inr rfl)
      · cases piece with
        | none => simpa [Reading.Follows] using all
        | some piece =>
          cases assemble_piece assembled
          dsimp only at all ⊢
          unfold Reading.Follows
          dsimp only
          cases received : receive limits hpack reading.state piece with
          | error code =>
            rw [received] at all
            dsimp only at all ⊢
            rw [all]
            exact readAll_failed rfl _
          | next client arrived =>
            rw [received] at all
            exact all

/-- The steps of a server read what the specification reads. -/
theorem Reading.readAll_step (maxBlock : Nat) {reading : Reading hpack.Table}
    (alive : reading.failed = false) (octets : Bytes) :
    reading.Follows limits hpack octets (nextStep maxBlock reading.receiving octets) := by
  have missing : readRaw octets = none → reading.Follows limits hpack octets .more := fun read => by
    unfold Reading.Follows Reading.readAll
    rw [rawFrames_none read]
    rfl
  unfold nextStep
  cases says : announced octets with
  | none =>
    refine missing ?_
    unfold announced at says
    split at says
    · next short =>
      obtain ⟨-, none⟩ | ⟨header, rest, length, rfl, -⟩ := readRaw_cases octets
      · exact none
      · simp at short; omega
    · cases says
  | some length =>
    dsimp only
    split
    · exact .inl (.inl rfl)
    · next small =>
      cases read : readRaw octets with
      | none => exact missing read
      | some found =>
        obtain ⟨raw, rest⟩ := found
        rw [announced_of_readRaw read] at says
        cases says
        exact readAll_frameStep maxBlock alive read (Nat.not_lt.1 small)

end Wandler.H2
